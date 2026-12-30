import Staleness.SymbolicPoly

/-!
# Satisfiability is hard for NP (Cook and Levin)

Every problem in NP reduces in polynomial time to the satisfiability of formulas in conjunctive normal
form with three literals per clause.
-/

namespace Staleness

open Polynomial

/-- A literal: a variable and the value that makes the literal true. -/
abbrev Lit := ℕ × Bool

/-- A clause with three literals. -/
abbrev Clause := Lit × (Lit × Lit)

def Lit.Holds (a : ℕ → Bool) (l : Lit) : Prop := a l.1 = l.2

def Clause.Holds (a : ℕ → Bool) (c : Clause) : Prop :=
  Lit.Holds a c.1 ∨ Lit.Holds a c.2.1 ∨ Lit.Holds a c.2.2

/-- Satisfiability of a formula with three literals per clause. -/
def Sat3 (φ : List Clause) : Prop := ∃ a : ℕ → Bool, ∀ c ∈ φ, Clause.Holds a c

/-! ### The input: a known tree -/

/-- The structure of a tree as a list of bits, in postorder with the right subtree first. -/
def bitsOf : Data → List Bool
  | .nil => [false]
  | .cons a b => bitsOf b ++ (bitsOf a ++ [true])

theorem bitsOf_length (x : Data) : (bitsOf x).length = x.size := by
  induction x with
  | nil => rfl
  | cons a b ha hb => simp [bitsOf, Data.size, ha, hb]; omega

/-- One step of the traversal of a tree with a stack. -/
def walk (s : List Data × List Bool) : List Data × List Bool :=
  bif s.1.isEmpty then s
  else bif decide (s.1.headD .nil = .nil) then (s.1.tail, false :: s.2)
  else ((s.1.headD .nil).hd :: (s.1.headD .nil).tl :: s.1.tail, true :: s.2)

theorem walk_run (x : Data) : ∀ (st : List Data) (o : List Bool),
    walk^[x.size] (x :: st, o) = (st, bitsOf x ++ o) ∧
    ∀ j < x.size, (walk^[j] (x :: st, o)).1 ≠ [] ∧
      sz (walk^[j] (x :: st, o)) ≤ sz (x :: st) + sz o + 5 * j + 1 := by
  induction x with
  | nil =>
    intro st o
    refine ⟨by simp [Data.size, walk, bitsOf], fun j hj => ?_⟩
    obtain rfl : j = 0 := by simpa [Data.size] using hj
    simp
  | cons a b ha hb =>
    intro st o
    have h1 : walk (Data.cons a b :: st, o) = (a :: b :: st, true :: o) := by
      simp [walk, Data.hd, Data.tl]
    obtain ⟨ha1, ha2⟩ := ha (b :: st) (true :: o)
    obtain ⟨hb1, hb2⟩ := hb st (bitsOf a ++ true :: o)
    have hszab : sz (Data.cons a b) = sz a + sz b + 1 := rfl
    have hoa : sz (bitsOf a ++ true :: o) ≤ 4 * a.size + 4 + sz o := by
      have h2 := sz_append (bitsOf a) (true :: o)
      have h3 := PolyTime.sz_bits' (bitsOf a)
      have h4 := sz_bool_le true
      rw [bitsOf_length] at h3
      simp only [sz_cons] at *; omega
    constructor
    · have e : (Data.cons a b).size = b.size + (a.size + 1) := by simp only [Data.size]; omega
      rw [e, Function.iterate_add_apply, Function.iterate_succ_apply, h1, ha1, hb1]
      simp [bitsOf]
    · intro j hj
      simp only [Data.size] at hj
      cases j with
      | zero => simp
      | succ j =>
        rw [Function.iterate_succ_apply, h1]
        have h4 := sz_bool_le true
        by_cases hja : j < a.size
        · obtain ⟨h2, h3⟩ := ha2 j hja
          refine ⟨h2, h3.trans ?_⟩
          simp only [sz_cons, hszab]; omega
        · obtain ⟨i, rfl⟩ : ∃ i, j = i + a.size := ⟨j - a.size, by omega⟩
          rw [Function.iterate_add_apply, ha1]
          obtain ⟨h2, h3⟩ := hb2 i (by omega)
          refine ⟨h2, h3.trans ?_⟩
          have : sz a = a.size := rfl
          simp only [sz_cons, hszab]; omega

/-- The known input as heap and stack of vectors, built from the list of bits. -/
def build (s : Heap × List Vec) (c : Bool) : Heap × List Vec :=
  bif c then (s.1 ++ [(s.2.headD [], s.2.tail.headD [])], oneAt s.1.length 1 :: s.2.tail.tail)
  else (s.1, [] :: s.2)

theorem build_spec {W : List Bool} (h0 : W[0]? = some false) (h1 : W[1]? = some true) (x : Data) :
    ∀ (H : Heap) (st : List Vec), ∃ H' v, (bitsOf x).foldl build (H, st) = (H', v :: st) ∧
      H <+: H' ∧ Den W H' x v := by
  induction x with
  | nil =>
    intro H st
    exact ⟨H, [], rfl, List.prefix_refl _, fun k => by simpa [rd] using h0⟩
  | cons a b ha hb =>
    intro H st
    obtain ⟨H1, vb, e1, p1, d1⟩ := hb H st
    obtain ⟨H2, va, e2, p2, d2⟩ := ha H1 (vb :: st)
    refine ⟨H2 ++ [(va, vb)], oneAt H2.length 1, ?_, (p1.trans p2).trans (List.prefix_append _ _), ?_⟩
    · simp only [bitsOf, List.foldl_append, e1, e2]
      simp [build]
    · refine ⟨H2.length, (va, vb), by simp, fun k => by simpa using oneAt_rd h0 h1 H2.length k, ?_, ?_⟩
      · exact d2.mono (List.prefix_refl _) (List.prefix_append _ _)
      · exact d1.mono (List.prefix_refl _) (p2.trans (List.prefix_append _ _))

/-! ### The certificate: an unknown list of bits -/

/-- The list given by the wires: wire `2 + 2 i` says that the list is not empty at this place, and wire
`3 + 2 i` contains the bit. -/
def certOf (a : ℕ → Bool) : ℕ → List Bool
  | 0 => []
  | i + 1 => bif a (2 + 2 * i) then a (3 + 2 * i) :: certOf a i else []

theorem certOf_length (a : ℕ → Bool) (m : ℕ) : (certOf a m).length ≤ m := by
  induction m with
  | zero => simp [certOf]
  | succ m ih => cases h : a (2 + 2 * m) <;> simp [certOf, h]; omega

theorem certOf_congr {a a' : ℕ → Bool} (m : ℕ) (h : ∀ i < 2 + 2 * m, a i = a' i) :
    certOf a m = certOf a' m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [certOf, certOf, h _ (by omega), h _ (by omega), ih fun i hi => h i (by omega)]

theorem certOf_surj (m : ℕ) : ∀ w : List Bool, w.length ≤ m →
    ∃ a : ℕ → Bool, a 0 = false ∧ a 1 = true ∧ certOf a m = w := by
  induction m with
  | zero =>
    intro w hw
    exact ⟨fun i => decide (i = 1), by simp, by simp, (List.length_eq_zero_iff.1 (by omega)).symm⟩
  | succ m ih =>
    intro w hw
    cases w with
    | nil =>
      refine ⟨fun i => decide (i = 1), by simp, by simp, ?_⟩
      have : decide (2 + 2 * m = 1) = false := by simp; omega
      simp [certOf, this]
    | cons c w =>
      obtain ⟨a, h0, h1, h2⟩ := ih w (by simpa using hw)
      refine ⟨fun i => if i = 2 + 2 * m then true else if i = 3 + 2 * m then c else a i, ?_, ?_, ?_⟩
      · simp only; rw [ite_eq_right (by omega), ite_eq_right (by omega), h0]
      · simp only; rw [ite_eq_right (by omega), ite_eq_right (by omega), h1]
      · have e : certOf (fun i => if i = 2 + 2 * m then true else if i = 3 + 2 * m then c else a i) m =
            w := by
          rw [← h2]
          refine certOf_congr m fun i hi => ?_
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        rw [certOf, e]
        have : ¬ 3 + 2 * m = 2 + 2 * m := by omega
        simp [this]

/-- One more entry of the unknown list; `t` is the heap node `cons nil nil`. -/
def addCert (t : ℕ) (s : Heap × Vec) (i : ℕ) : Heap × Vec :=
  (s.1 ++ [(oneAt t (3 + 2 * i), s.2)], oneAt s.1.length (2 + 2 * i))

theorem addCert_spec {W : List Bool} {a : ℕ → Bool} (m : ℕ) (hW : ∀ i < 2 + 2 * m, W[i]? = some (a i))
    (ha : a 0 = false) {H : Heap} {t : ℕ} (ht : H[t]? = some ([], [])) :
    ∃ H' v, (List.range m).foldl (addCert t) (H, []) = (H', v) ∧ H <+: H' ∧
      Den W H' (enc (certOf a m)) v := by
  have h0 : W[0]? = some false := by rw [hW 0 (by omega), ha]
  induction m with
  | zero => exact ⟨H, [], rfl, List.prefix_refl _, fun k => by simpa [rd] using h0⟩
  | succ m ih =>
    obtain ⟨H', v, e, p, d⟩ := ih fun i hi => hW i (by omega)
    refine ⟨H' ++ [(oneAt t (3 + 2 * m), v)], oneAt H'.length (2 + 2 * m), ?_,
      p.trans (List.prefix_append _ _), ?_⟩
    · rw [List.range_succ, List.foldl_append, e]; rfl
    · have r1 := oneAt_rd h0 (hW (2 + 2 * m) (by omega)) H'.length
      have r2 := oneAt_rd h0 (hW (3 + 2 * m) (by omega)) t
      cases hc : a (2 + 2 * m) with
      | false =>
        rw [certOf, hc]
        intro k
        simpa [hc] using r1 k
      | true =>
        rw [certOf, hc]
        refine ⟨H'.length, (oneAt t (3 + 2 * m), v), by simp, fun k => by simpa [hc] using r1 k, ?_,
          d.mono (List.prefix_refl _) (List.prefix_append _ _)⟩
        -- the bit
        cases hb : a (3 + 2 * m) with
        | false => intro k; simpa [hb] using r2 k
        | true =>
          have ht' : (H' ++ [(oneAt t (3 + 2 * m), v)])[t]? = some ([], []) := by
            obtain ⟨T, hT⟩ := p.trans (List.prefix_append H' [(oneAt t (3 + 2 * m), v)])
            rw [← hT]
            have : t < H.length := by
              by_contra hc
              rw [List.getElem?_eq_none (by omega)] at ht
              simp at ht
            rw [List.getElem?_append_left this, ht]
          exact ⟨t, ([], []), ht', fun k => by simpa [hb] using r2 k,
            fun k => by simpa [rd] using h0, fun k => by simpa [rd] using h0⟩

/-! ### The formula -/

/-- The symbolic input: the pair of the known tree `x` and a certificate of length at most `m`. -/
def startSt (x : List Bool) (m : ℕ) : St :=
  let s := x.foldl build ([], [])
  let r := (List.range m).foldl (addCert s.1.length) (s.1 ++ [([], [])], [])
  ([], (r.1 ++ [(s.2.headD [], r.2)], oneAt r.1.length 1))

/-- The wire `i`, if it has a value when gate number `j` is computed; otherwise the constant false. -/
def fix (j i : ℕ) : ℕ := bif decide (i < j) then i else 0

/-- The clauses for "wire `j` is the NAND of the wires of `g`". -/
def gateClauses (j : ℕ) (g : ℕ × ℕ) : List Clause :=
  [((fix j g.1, false), ((fix j g.2, false), (j, false))),
   ((fix j g.1, true), ((j, true), (j, true))),
   ((fix j g.2, true), ((j, true), (j, true)))]

/-- The formula for a circuit with `b` input wires and output wire `c`. -/
def circuitCNF (b : ℕ) (G : Gates) (c : ℕ) : List Clause :=
  ((0, false), ((0, false), (0, false))) :: ((1, true), ((1, true), (1, true))) ::
    ((c, true), ((c, true), (c, true))) ::
    (List.range G.length).flatMap fun i => gateClauses (b + i) (G.getD i (0, 0))

theorem gateClauses_iff {a : ℕ → Bool} (h0 : a 0 = false) {j : ℕ} {g : ℕ × ℕ} :
    (∀ c ∈ gateClauses j g, Clause.Holds a c) ↔ a j = nand ((List.range j).map a) g := by
  have hf : ∀ i, a (fix j i) = ((List.range j).map a).getD i false := by
    intro i
    by_cases hi : i < j <;> simp [fix, hi, List.getD_eq_getElem?_getD, h0]
  simp only [gateClauses, List.forall_mem_cons, Clause.Holds, Lit.Holds, hf, nand]
  cases a j <;> cases ((List.range j).map a).getD g.1 false <;>
    cases ((List.range j).map a).getD g.2 false <;> simp

theorem run_eq_map {a : ℕ → Bool} {b : ℕ} (G : Gates)
    (h : ∀ i < G.length, a (b + i) = nand ((List.range (b + i)).map a) (G.getD i (0, 0))) :
    run ((List.range b).map a) G = (List.range (b + G.length)).map a := by
  induction G using List.reverseRecOn with
  | nil => rfl
  | append_singleton G g ih =>
    have h1 := ih fun i hi => by
      have := h i (by simp; omega)
      rwa [List.getD_append _ _ _ _ hi] at this
    have h2 := h G.length (by simp)
    rw [run_append, h1]
    simp only [run, List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton]
    rw [← Nat.add_assoc, List.range_succ, List.map_append, List.map_singleton, h2]
    simp [List.getD_eq_getElem?_getD]

theorem circuitCNF_iff {a : ℕ → Bool} {b : ℕ} {G : Gates} {c : ℕ} :
    (∀ d ∈ circuitCNF b G c, Clause.Holds a d) ↔ a 0 = false ∧ a 1 = true ∧ a c = true ∧
      ∀ i < G.length, a (b + i) = nand ((List.range (b + i)).map a) (G.getD i (0, 0)) := by
  simp only [circuitCNF, List.forall_mem_cons, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    have h0' : a 0 = false := by simpa [Clause.Holds, Lit.Holds] using h0
    exact ⟨h0', by simpa [Clause.Holds, Lit.Holds] using h1, by simpa [Clause.Holds, Lit.Holds] using h2,
      fun i hi => (gateClauses_iff h0').1 fun d hd => h3 d ⟨i, hi, hd⟩⟩
  · rintro ⟨h0, h1, h2, h3⟩
    refine ⟨by simp [Clause.Holds, Lit.Holds, h0], by simp [Clause.Holds, Lit.Holds, h1],
      by simp [Clause.Holds, Lit.Holds, h2], ?_⟩
    rintro d ⟨i, hi, hd⟩
    exact (gateClauses_iff h0).2 (h3 i hi) d hd

/-- The formula for: program `p` accepts the pair of `x` and some certificate of length at most `m`
within `N` time units. -/
def cookLevin (p : Prog) (x : List Bool) (m N : ℕ) : List Clause :=
  let s := sym (2 + 2 * m) N p (startSt x m)
  let c := nonnil (2 + 2 * m) s.1 s.2.1.length s.2.2
  circuitCNF (2 + 2 * m) c.1 c.2

theorem startSt_spec {W : List Bool} {a : ℕ → Bool} (x : Data) (m : ℕ)
    (hW : ∀ i < 2 + 2 * m, W[i]? = some (a i)) (h0 : a 0 = false) (h1 : a 1 = true) :
    SDen W (startSt (bitsOf x) m) (.cons x (enc (certOf a m))) := by
  have h0' : W[0]? = some false := by rw [hW 0 (by omega), h0]
  have h1' : W[1]? = some true := by rw [hW 1 (by omega), h1]
  obtain ⟨H, v, e, _, d⟩ := build_spec h0' h1' x [] []
  obtain ⟨H', u, e', p', d'⟩ := addCert_spec m hW h0 (H := H ++ [([], [])]) (t := H.length) (by simp)
  simp only [startSt, SDen, e, e', List.headD_cons]
  refine ⟨H'.length, (v, u), by simp, fun k => by
    have := oneAt_rd h0' h1' H'.length k
    simpa [run] using this, ?_, ?_⟩
  · exact d.mono (List.prefix_refl _)
      (((List.prefix_append _ _).trans p').trans (List.prefix_append _ _))
  · exact d'.mono (List.prefix_refl _) (List.prefix_append _ _)

theorem cookLevin_spec (p : Prog) (x : Data) (m N : ℕ) (V : List Bool → Bool)
    (hV : ∀ w : List Bool, w.length ≤ m → ∃ t ≤ N, Run p (.cons x (enc w)) (enc (V w)) t) :
    Sat3 (cookLevin p (bitsOf x) m N) ↔ ∃ w : List Bool, w.length ≤ m ∧ V w = true := by
  -- the value of the output wire
  have key : ∀ a : ℕ → Bool, a 0 = false → a 1 = true →
      let s := sym (2 + 2 * m) N p (startSt (bitsOf x) m)
      let c := nonnil (2 + 2 * m) s.1 s.2.1.length s.2.2
      (run ((List.range (2 + 2 * m)).map a) c.1)[c.2]? = some (V (certOf a m)) := by
    intro a h0 h1
    have hb : ((List.range (2 + 2 * m)).map a).length = 2 + 2 * m := by simp
    have hW : ∀ i < 2 + 2 * m, ((List.range (2 + 2 * m)).map a)[i]? = some (a i) := by
      intro i hi; simp [hi]
    have h0' : ((List.range (2 + 2 * m)).map a)[0]? = some false := by rw [hW 0 (by omega), h0]
    have h1' : ((List.range (2 + 2 * m)).map a)[1]? = some true := by rw [hW 1 (by omega), h1]
    obtain ⟨t, ht, hr⟩ := hV (certOf a m) (certOf_length a m)
    have h2 := sym_spec hb h0' h1' N p hr ht _ (startSt_spec x m hW h0 h1)
    have h3 := nonnil_spec hb h0' h2
    simp only
    rw [h3]
    cases V (certOf a m) <;> simp [enc]
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨h0, h1, h2, h3⟩ := circuitCNF_iff.1 ha
    refine ⟨certOf a m, certOf_length a m, ?_⟩
    have := key a h0 h1
    simp only at this
    rw [run_eq_map _ h3] at this
    obtain ⟨i, hi, e⟩ : ∃ i, _ ∧ a i = V (certOf a m) := by
      rw [List.getElem?_map, Option.map_eq_some_iff] at this
      exact this
    have hi' := List.getElem?_eq_some_iff.1 hi
    obtain ⟨_, hi''⟩ := hi'
    rw [List.getElem_range] at hi''
    rw [← e, ← hi'']; exact h2
  · rintro ⟨w, hw, hVw⟩
    obtain ⟨a₀, h0, h1, h2⟩ := certOf_surj m w hw
    have hk := key a₀ h0 h1
    simp only at hk
    rw [h2, hVw] at hk
    set s := sym (2 + 2 * m) N p (startSt (bitsOf x) m) with hs
    set c := nonnil (2 + 2 * m) s.1 s.2.1.length s.2.2 with hc
    set W := run ((List.range (2 + 2 * m)).map a₀) c.1 with hWdef
    have hget : ∀ (i : ℕ) (z : Bool), W[i]? = some z → W.getD i false = z := by
      intro i z h; rw [List.getD_eq_getElem?_getD, h]; rfl
    have hinit : ∀ i < 2 + 2 * m, W.getD i false = a₀ i := fun i hi =>
      hget _ _ (prefix_get (prefix_run _ _) (by simp [hi]))
    refine ⟨fun i => W.getD i false, ?_⟩
    show ∀ d ∈ circuitCNF (2 + 2 * m) c.1 c.2, Clause.Holds (fun i => W.getD i false) d
    rw [circuitCNF_iff]
    refine ⟨by rw [hinit 0 (by omega), h0], by rw [hinit 1 (by omega), h1], hget _ _ hk, fun i hi => ?_⟩
    -- the wires computed so far are a prefix of all wires
    have hsplit : c.1 = c.1.take i ++ (c.1.getD i (0, 0) :: c.1.drop (i + 1)) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
        ← List.drop_eq_getElem_cons hi, List.take_append_drop]
    set U := run ((List.range (2 + 2 * m)).map a₀) (c.1.take i) with hU
    have hUl : U.length = 2 + 2 * m + i := by
      rw [hU, run_length]; simp; omega
    have hWU : W = run (U ++ [nand U (c.1.getD i (0, 0))]) (c.1.drop (i + 1)) := by
      rw [hWdef, hsplit, run_append]
      rw [← hsplit]; rfl
    have hp : U ++ [nand U (c.1.getD i (0, 0))] <+: W := by rw [hWU]; exact prefix_run _ _
    have hUmap : (List.range (2 + 2 * m + i)).map (fun j => W.getD j false) = U := by
      refine List.ext_getElem (by simp [hUl]) fun j h1 h2 => ?_
      rw [List.getElem_map, List.getElem_range]
      refine hget _ _ (prefix_get ((List.prefix_append _ _).trans hp) ?_)
      exact List.getElem?_eq_getElem h2
    rw [hUmap]
    refine hget _ _ (prefix_get hp ?_)
    rw [← hUl]; simp

/-! ### Polynomial time -/

namespace PolyTime

variable {α : Type} [Enc α]

theorem dataHd {f : α → Data} (hf : PolyTime f) : PolyTime fun a => (f a).hd := by
  have : PolyTime fun x : Data => x.hd := ⟨.hd, X, fun a => ⟨_, .hd _, by simp [sz]⟩⟩
  exact this.comp hf

theorem dataTl {f : α → Data} (hf : PolyTime f) : PolyTime fun a => (f a).tl := by
  have : PolyTime fun x : Data => x.tl := ⟨.tl, X, fun a => ⟨_, .tl _, by simp [sz]⟩⟩
  exact this.comp hf

theorem dataNil {f : α → Data} (hf : PolyTime f) : PolyTime fun a => decide (f a = .nil) := by
  refine ite_enc hf (const false) (const true) _ ?_ ?_ <;> intro a h
  · simpa [enc] using h
  · simpa [enc] using h

theorem walk_poly : PolyTime walk := by
  have h1 : PolyTime fun s : List Data × List Bool => s.1.headD .nil := by fun_prop
  exact cond (by fun_prop) (by fun_prop) (cond (dataNil h1) (by fun_prop)
    (pair (cons (dataHd h1) (cons (dataTl h1) (by fun_prop))) (by fun_prop)))

theorem bitsOf_poly : PolyTime bitsOf := by
  have hs : PolySize fun x : Data => sz x := PolySize.size
  refine while_ (β := Data) (init := fun x => ([x], [])) (step := walk) (by fun_prop) walk_poly
    (T := fun x => sz x) (S := fun x => 6 * sz x + 10) hs
    (((PolySize.const 6).mul hs).add (PolySize.const 10)) fun x => ?_
  obtain ⟨h1, h2⟩ := walk_run x [] []
  rw [List.append_nil] at h1
  refine ⟨x.size, le_rfl, h1, fun j hj => (h2 j hj).1, fun j hj => ?_⟩
  have e : sz x = x.size := rfl
  rcases hj.lt_or_eq with hj | rfl
  · have := (h2 j hj).2
    simp only [sz_cons, sz_nil] at this; omega
  · rw [h1]
    have h3 := sz_bits' (bitsOf x)
    rw [bitsOf_length] at h3
    simp only [sz_prod, sz_nil]; omega

/-- The size of the input as a number. -/
theorem size_poly : PolyTime fun a : α => sz a := by
  have h : PolyTime fun a : α => enc a := ⟨.id, X, fun a => ⟨_, .id _, by simp [sz]⟩⟩
  have := length (bitsOf_poly.comp h)
  simp only [bitsOf_length] at this
  exact this

theorem oneAt {f g : α → ℕ} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun a => oneAt (f a) (g a) := by
  unfold Staleness.oneAt; fun_prop

theorem oneAt_small {n w X Y : ℕ} (hw : w ≤ X) (hn : n + 1 ≤ Y) : VSmall X Y (Staleness.oneAt n w) := by
  refine ⟨by simp [Staleness.oneAt]; omega, fun u hu => ?_⟩
  simp only [Staleness.oneAt, List.mem_append, List.mem_replicate, List.mem_singleton] at hu
  omega

/-- Size of a heap with small vectors. -/
theorem heap_sz {X Y : ℕ} {H : Heap} (hl : H.length ≤ Y)
    (h : ∀ p ∈ H, VSmall X Y p.1 ∧ VSmall X Y p.2) :
    sz H ≤ Y * (2 * (Y * (2 * X + 2) + 1) + 2) + 1 := by
  refine (sz_list_le H (2 * (Y * (2 * X + 2) + 1) + 1) fun p hp => ?_).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hl) 1)
  obtain ⟨u, v⟩ := p
  have h4 := (h _ hp).1.sz
  have h5 := (h _ hp).2.sz
  simp only [sz_prod] at *; omega

theorem build_small (n : ℕ) (l : List Bool) : ∀ (s : Heap × List Vec),
    s.1.length + l.length ≤ n → s.2.length + l.length ≤ n →
    (∀ p ∈ s.1, VSmall 1 n p.1 ∧ VSmall 1 n p.2) → (∀ v ∈ s.2, VSmall 1 n v) →
    (l.foldl build s).1.length ≤ n ∧ (l.foldl build s).2.length ≤ n ∧
    (∀ p ∈ (l.foldl build s).1, VSmall 1 n p.1 ∧ VSmall 1 n p.2) ∧
    ∀ v ∈ (l.foldl build s).2, VSmall 1 n v := by
  induction l with
  | nil => intro s h1 h2 h3 h4; exact ⟨by simpa using h1, by simpa using h2, h3, h4⟩
  | cons c l ih =>
    rintro ⟨H, st⟩ h1 h2 h3 h4
    simp only [List.length_cons] at h1 h2
    have hnil : VSmall 1 n [] := ⟨by simp, by simp⟩
    have hhead : ∀ st' : List Vec, (∀ v ∈ st', VSmall 1 n v) → VSmall 1 n (st'.headD []) := by
      intro st' h; cases st' with
      | nil => exact hnil
      | cons v st' => exact h v (by simp)
    have htail : ∀ v ∈ st.tail, VSmall 1 n v := fun v hv => h4 v (List.mem_of_mem_tail hv)
    rw [List.foldl_cons]
    cases c with
    | false =>
      refine ih (H, [] :: st) (by simp only; omega) (by simp only [List.length_cons]; omega) h3 ?_
      intro v hv
      rcases List.mem_cons.1 hv with rfl | hv
      · exact hnil
      · exact h4 v hv
    | true =>
      refine ih (H ++ [(st.headD [], st.tail.headD [])], Staleness.oneAt H.length 1 :: st.tail.tail)
        (by simp only [List.length_append, List.length_singleton]; omega)
        (by simp only [List.length_cons, List.length_tail]; omega) ?_ ?_
      · intro p hp
        rcases List.mem_append.1 hp with hp | hp
        · exact h3 p hp
        · obtain rfl : p = _ := List.mem_singleton.1 hp
          exact ⟨hhead _ h4, hhead _ htail⟩
      · intro v hv
        rcases List.mem_cons.1 hv with rfl | hv
        · exact oneAt_small le_rfl (by omega)
        · exact htail v (List.mem_of_mem_tail hv)

theorem build_poly {f : α → List Bool} (hf : PolyTime f) :
    PolyTime fun a => (f a).foldl build ([], []) := by
  have hn := hf.size
  have c := fun n => PolySize.const (α := α) n
  refine foldl (h := fun _ s c => build s c) hf (by fun_prop) ?_
    (S := fun a => (sz (f a) * (2 * (sz (f a) * (2 * 1 + 2) + 1) + 2) + 1) +
      (sz (f a) * (sz (f a) * (2 * 1 + 2) + 1 + 1) + 1) + 1)
    ((((hn.mul (((c 2).mul ((hn.mul (c _)).add (c 1))).add (c 2))).add (c 1)).add
      ((hn.mul (((hn.mul (c _)).add (c 1)).add (c 1))).add (c 1))).add (c 1)) ?_
  · have h1 : PolyTime fun p : Bool × (α × (Heap × List Vec)) =>
        Staleness.oneAt p.2.2.1.length 1 := oneAt (by fun_prop) (by fun_prop)
    exact cond (by fun_prop) (pair (by fun_prop) (cons h1 (by fun_prop))) (by fun_prop)
  · intro a l hl
    have h0 := hl.length_le.trans (length_lt_sz (f a)).le
    obtain ⟨h1, h2, h3, h4⟩ := build_small (sz (f a)) l ([], []) (by simpa using h0) (by simpa using h0)
      (by simp) (by simp)
    have h5 := heap_sz h1 h3
    have h6 := (sz_list_le _ (sz (f a) * (2 * 1 + 2) + 1) fun v hv => (h4 v hv).sz).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ h2) 1)
    set r := l.foldl _ _
    obtain ⟨r1, r2⟩ := r
    simp only [sz_prod] at *; omega

theorem addCert_small {X Y t : ℕ} (ht : t + 1 ≤ Y) (l : List ℕ) : ∀ (s : Heap × Vec),
    s.1.length + l.length ≤ Y → (∀ i ∈ l, 3 + 2 * i ≤ X) →
    (∀ p ∈ s.1, VSmall X Y p.1 ∧ VSmall X Y p.2) → VSmall X Y s.2 →
    (l.foldl (addCert t) s).1.length ≤ Y ∧
    (∀ p ∈ (l.foldl (addCert t) s).1, VSmall X Y p.1 ∧ VSmall X Y p.2) ∧
    VSmall X Y (l.foldl (addCert t) s).2 := by
  induction l with
  | nil => intro s h1 _ h3 h4; exact ⟨by simpa using h1, h3, h4⟩
  | cons i l ih =>
    rintro ⟨H, v⟩ h1 h2 h3 h4
    simp only [List.length_cons] at h1
    have hi := h2 i (by simp)
    rw [List.foldl_cons]
    refine ih (H ++ [(Staleness.oneAt t (3 + 2 * i), v)], Staleness.oneAt H.length (2 + 2 * i))
      (by simp only [List.length_append, List.length_singleton]; omega)
      (fun j hj => h2 j (by simp [hj])) ?_ (oneAt_small (by omega) (by omega))
    intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact h3 p hp
    · obtain rfl : p = _ := List.mem_singleton.1 hp
      exact ⟨oneAt_small hi ht, h4⟩

theorem addCert_poly {t m : α → ℕ} {H : α → Heap} (ht : PolyTime t) (hm : PolyTime m)
    (hH : PolyTime H) : PolyTime fun a => (List.range (m a)).foldl (addCert (t a)) (H a, []) := by
  let B : α → ℕ := fun a => sz (t a) + sz (m a) + sz (H a) + 3
  have hB : PolySize B := ((ht.size.add hm.size).add hH.size).add (PolySize.const 3)
  have c := fun n => PolySize.const (α := α) n
  have h1 := (hB.mul (((c 2).mul hB).add (c 2))).add (c 1)
  refine foldl (h := fun a s i => addCert (t a) s i) (range hm) (by fun_prop) ?_
    (S := fun a => (B a * (2 * (B a * (2 * B a + 2) + 1) + 2) + 1) + (B a * (2 * B a + 2) + 1) + 1)
    ((((hB.mul (((c 2).mul h1).add (c 2))).add (c 1)).add h1).add (c 1)) ?_
  · have ht' : PolyTime fun p : ℕ × (α × (Heap × Vec)) => t p.2.1 :=
      ht.comp (f := fun p : ℕ × (α × (Heap × Vec)) => p.2.1) (by fun_prop)
    have h2 := oneAt ht' (g := fun p : ℕ × (α × (Heap × Vec)) => 3 + 2 * p.1) (by fun_prop)
    have h3 := oneAt (f := fun p : ℕ × (α × (Heap × Vec)) => p.2.2.1.length)
      (g := fun p => 2 + 2 * p.1) (by fun_prop) (by fun_prop)
    unfold addCert; fun_prop
  · intro a l hl
    have h2 := nat_lt_sz (t a)
    have h3 := nat_lt_sz (m a)
    have h4 := length_lt_sz (H a)
    have h5 := hl.length_le
    rw [List.length_range] at h5
    have hm' := sz_nat (m a)
    obtain ⟨h6, h7, h8⟩ := addCert_small (X := B a) (Y := B a) (t := t a)
      (by simp only [B]; omega) l (H a, []) (by simp only [B]; omega)
      (fun i hi => by have := List.mem_range.1 (hl.subset hi); simp only [B]; omega)
      (fun p hp => by
        obtain ⟨u, v⟩ := p
        have := sz_le_of_mem hp
        simp only [sz_prod] at this
        exact ⟨(vsmall_sz u).mono (by simp only [B]; omega) (by simp only [B]; omega),
          (vsmall_sz v).mono (by simp only [B]; omega) (by simp only [B]; omega)⟩)
      ⟨by simp, by simp⟩
    have h9 := heap_sz h6 h7
    have h10 := h8.sz
    set r := l.foldl _ _
    obtain ⟨r1, r2⟩ := r
    simp only [sz_prod] at *; omega

theorem startSt_poly {x : α → List Bool} {m : α → ℕ} (hx : PolyTime x) (hm : PolyTime m) :
    PolyTime fun a => startSt (x a) (m a) := by
  have h1 := build_poly hx
  have h2 := addCert_poly (t := fun a => ((x a).foldl build ([], [])).1.length)
    (H := fun a => ((x a).foldl build ([], [])).1 ++ [([], [])]) (by fun_prop) hm (by fun_prop)
  have h3 := oneAt (length (fst h2)) (const 1)
  have h4 : PolyTime fun a => ((x a).foldl build ([], [])).2.headD [] := headD (snd h1) (const [])
  exact pair (const []) (pair (append (fst h2) (cons (pair h4 (snd h2)) (const []))) h3)

theorem circuitCNF_poly {b c : α → ℕ} {G : α → Gates} (hb : PolyTime b) (hG : PolyTime G)
    (hc : PolyTime c) : PolyTime fun a => circuitCNF (b a) (G a) (c a) := by
  unfold circuitCNF gateClauses fix; fun_prop

theorem cookLevin_poly (p : Prog) {x : α → List Bool} {m N : α → ℕ} (hx : PolyTime x)
    (hm : PolyTime m) (hN : PolyTime N) : PolyTime fun a => cookLevin p (x a) (m a) (N a) := by
  have h1 := sym p (b := fun a => 2 + 2 * m a) (by fun_prop) hN (startSt_poly hx hm)
  exact circuitCNF_poly (by fun_prop) (by fun_prop) (by fun_prop)

end PolyTime

/-- **Cook–Levin.** Every problem in NP reduces to satisfiability with three literals per clause. -/
theorem sat3_hard {α : Type} [Enc α] {L : α → Prop} (hL : InNP L) : Reduces L Sat3 := by
  obtain ⟨V, Q, ⟨p, P, hp⟩, hV⟩ := hL
  let m : α → ℕ := fun a => Q.eval (sz a)
  let N : α → ℕ := fun a => P.eval (sz a + 4 * m a + 2)
  have hm : PolyTime m := PolyTime.polyEval Q PolyTime.size_poly
  have hsz : PolyTime fun a : α => sz a := PolyTime.size_poly
  have hN : PolyTime N := PolyTime.polyEval P (f := fun a => sz a + 4 * m a + 2) (by fun_prop)
  have hx : PolyTime fun a : α => bitsOf (enc a) :=
    PolyTime.bitsOf_poly.comp ⟨.id, X, fun a => ⟨_, .id _, by simp [sz]⟩⟩
  refine ⟨fun a => cookLevin p (bitsOf (enc a)) (m a) (N a), PolyTime.cookLevin_poly p hx hm hN,
    fun a => ?_⟩
  rw [hV a, cookLevin_spec p (enc a) (m a) (N a) (fun w => V (a, w))]
  intro w hw
  obtain ⟨t, h1, h2⟩ := hp (a, w)
  refine ⟨t, h2.trans (eval_mono P ?_), h1⟩
  have := PolyTime.sz_bits' w
  simp only [sz_prod]; omega

end Staleness
