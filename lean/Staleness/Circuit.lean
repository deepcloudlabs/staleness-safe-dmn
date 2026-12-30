import Staleness.PolyTime

/-!
# Circuits of NAND gates and symbolic trees

The proof that satisfiability is hard for NP (Cook and Levin) executes a program on a partly unknown
input.  Wires are numbered; wire 0 is constantly false and wire 1 constantly true.  Gate number `i` gets
the wire `b + i`, where `b` is the number of input wires.  An unknown tree is represented by a vector of
wires over a heap: wire `k` of the vector says that the tree is `cons a b`, where `a` and `b` are given by
the `k`-th heap node.  If all wires are false, the tree is `nil`.
-/

namespace Staleness

abbrev Gates := List (ℕ × ℕ)
abbrev Vec := List ℕ
abbrev Heap := List (Vec × Vec)

/-- Value of a NAND gate; wires without a value count as false. -/
def nand (W : List Bool) (g : ℕ × ℕ) : Bool := !(W.getD g.1 false && W.getD g.2 false)

/-- The values of all wires. -/
def run (W : List Bool) (G : Gates) : List Bool := G.foldl (fun W g => W ++ [nand W g]) W

theorem run_append (W : List Bool) (G G' : Gates) : run W (G ++ G') = run (run W G) G' := by
  simp [run]

theorem prefix_run (W : List Bool) (G : Gates) : W <+: run W G := by
  induction G generalizing W with
  | nil => exact List.prefix_refl _
  | cons g G ih => exact (List.prefix_append W _).trans (ih _)

theorem run_length (W : List Bool) (G : Gates) : (run W G).length = W.length + G.length := by
  induction G generalizing W with
  | nil => rfl
  | cons g G ih =>
    have := ih (W ++ [nand W g])
    simp only [run, List.foldl_cons, List.length_cons, List.length_append, List.length_nil]
      at *
    omega

theorem prefix_get {W W' : List Bool} (h : W <+: W') {i : ℕ} {z : Bool} (hz : W[i]? = some z) :
    W'[i]? = some z := by
  obtain ⟨T, rfl⟩ := h
  have : i < W.length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at hz
    simp at hz
  rw [List.getElem?_append_left this, hz]

/-- The conjunction of the pair of wires has the value `z`, now and after any extension. -/
def Stab (W : List Bool) (p : ℕ × ℕ) (z : Bool) : Prop :=
  ∀ W', W <+: W' → (W'.getD p.1 false && W'.getD p.2 false) = z

theorem Stab.mono {W W' p z} (h : Stab W p z) (hW : W <+: W') : Stab W' p z :=
  fun V hV => h V (hW.trans hV)

theorem stab_of_get {W : List Bool} {i j : ℕ} {y z : Bool} (hi : W[i]? = some y)
    (hj : W[j]? = some z) : Stab W (i, j) (y && z) := by
  intro V hV
  simp [List.getD_eq_getElem?_getD, prefix_get hV hi, prefix_get hV hj]

theorem stab_of_left {W : List Bool} {i : ℕ} (j : ℕ) (hi : W[i]? = some false) :
    Stab W (i, j) false := by
  intro V hV
  simp [List.getD_eq_getElem?_getD, prefix_get hV hi]

/-- Gates for the disjunction of the conjunctions of the given pairs; the second component is the output
wire. -/
def orAnd (b : ℕ) (G : Gates) (ps : List (ℕ × ℕ)) : Gates × ℕ :=
  ps.foldl (fun s p => (s.1 ++ [(s.2, s.2), p, (b + s.1.length, b + s.1.length + 1)],
    b + s.1.length + 2)) (G, 0)

theorem orAnd_go (b : ℕ) (W₀ : List Bool) (hb : W₀.length = b) (ps : List (ℕ × ℕ)) :
    ∀ (G : Gates) (a : ℕ),
      let r := ps.foldl (fun (s : Gates × ℕ) p =>
        (s.1 ++ [(s.2, s.2), p, (b + s.1.length, b + s.1.length + 1)], b + s.1.length + 2)) (G, a)
      G <+: r.1 ∧ ∀ (z₀ : Bool) (zs : List Bool), (run W₀ G)[a]? = some z₀ →
        List.Forall₂ (Stab (run W₀ G)) ps zs → (run W₀ r.1)[r.2]? = some (z₀ || zs.any _root_.id) := by
  induction ps with
  | nil =>
    intro G a
    refine ⟨List.prefix_refl _, fun z₀ zs h0 h => ?_⟩
    cases h
    simpa using h0
  | cons p ps ih =>
    intro G a
    simp only [List.foldl_cons]
    set G' := G ++ [(a, a), p, (b + G.length, b + G.length + 1)] with hG'
    obtain ⟨h1, h2⟩ := ih G' (b + G.length + 2)
    refine ⟨(List.prefix_append G _).trans h1, fun z₀ zs h0 h => ?_⟩
    cases h with
    | @cons _ z _ zs hz hzs =>
      have hW : run W₀ G <+: run W₀ G' := by rw [hG', run_append]; exact prefix_run _ _
      have hlen : (run W₀ G).length = b + G.length := by rw [run_length, hb]
      have hval : (run W₀ G')[b + G.length + 2]? = some (z₀ || z) := by
        rw [hG', run_append]
        generalize run W₀ G = W at *
        have e1 : nand W (a, a) = !z₀ := by simp [nand, List.getD_eq_getElem?_getD, h0]
        have e2 : nand (W ++ [!z₀]) p = !z := by
          have := hz (W ++ [!z₀]) (List.prefix_append _ _)
          simp only [nand, this]
        have e3 : nand (W ++ [!z₀] ++ [!z]) (b + G.length, b + G.length + 1) = (z₀ || z) := by
          rw [← hlen]
          simp [nand, List.getD_eq_getElem?_getD, List.getElem?_append]
        simp only [run, List.foldl_cons, List.foldl_nil, e1, e2, e3]
        rw [← hlen]
        simp [List.getElem?_append]
      have := h2 (z₀ || z) zs hval (hzs.imp fun _ _ h => h.mono hW)
      simpa [Bool.or_assoc] using this

theorem orAnd_prefix (b : ℕ) (G : Gates) (ps : List (ℕ × ℕ)) : G <+: (orAnd b G ps).1 :=
  (orAnd_go b (List.replicate b false) (by simp) ps G 0).1

theorem orAnd_spec {b : ℕ} {W₀ : List Bool} (hb : W₀.length = b) (h0 : W₀[0]? = some false)
    {G : Gates} {ps : List (ℕ × ℕ)} {zs : List Bool} (h : List.Forall₂ (Stab (run W₀ G)) ps zs) :
    (run W₀ (orAnd b G ps).1)[(orAnd b G ps).2]? = some (zs.any _root_.id) := by
  have := (orAnd_go b W₀ hb ps G 0).2 false zs (prefix_get (prefix_run _ _) h0) h
  rw [Bool.false_or] at this
  exact this

/-- Several disjunctions. -/
def mapOr (b : ℕ) (G : Gates) : List (List (ℕ × ℕ)) → Gates × Vec
  | [] => (G, [])
  | ps :: pss =>
    let r := orAnd b G ps
    let s := mapOr b r.1 pss
    (s.1, r.2 :: s.2)

theorem mapOr_prefix (b : ℕ) (pss : List (List (ℕ × ℕ))) : ∀ G : Gates, G <+: (mapOr b G pss).1 := by
  induction pss with
  | nil => intro G; exact List.prefix_refl _
  | cons ps pss ih => intro G; exact (orAnd_prefix b G ps).trans (ih _)

theorem mapOr_length (b : ℕ) (pss : List (List (ℕ × ℕ))) :
    ∀ G : Gates, (mapOr b G pss).2.length = pss.length := by
  induction pss with
  | nil => intro G; rfl
  | cons ps pss ih => intro G; simp [mapOr, ih]

theorem run_mono {W₀ : List Bool} {G G' : Gates} (h : G <+: G') : run W₀ G <+: run W₀ G' := by
  obtain ⟨T, rfl⟩ := h
  rw [run_append]; exact prefix_run _ _

theorem mapOr_spec {b : ℕ} {W₀ : List Bool} (hb : W₀.length = b) (h0 : W₀[0]? = some false)
    (pss : List (List (ℕ × ℕ))) : ∀ (G : Gates) (bs : List Bool),
    List.Forall₂ (fun ps z => ∃ zs, List.Forall₂ (Stab (run W₀ G)) ps zs ∧ z = zs.any _root_.id) pss bs →
    List.Forall₂ (fun w z => (run W₀ (mapOr b G pss).1)[w]? = some z) (mapOr b G pss).2 bs := by
  induction pss with
  | nil => intro G bs h; cases h; exact .nil
  | cons ps pss ih =>
    intro G bs h
    cases h with
    | @cons _ z _ bs hz hbs =>
      obtain ⟨zs, hzs, rfl⟩ := hz
      have h1 := orAnd_spec hb h0 hzs
      refine .cons (prefix_get (run_mono (mapOr_prefix b pss _)) h1) (ih _ _ (hbs.imp ?_))
      rintro _ z ⟨zs, h, e⟩
      exact ⟨zs, h.imp fun _ _ h => h.mono (run_mono (orAnd_prefix b G ps)), e⟩

/-! ### Symbolic trees -/

/-- Value of the `k`-th wire of a vector.  Missing entries refer to wire 0. -/
def rd (W : List Bool) (v : Vec) (k : ℕ) : Option Bool := W[v.getD k 0]?

/-- The vector `v` denotes the tree. -/
def Den (W : List Bool) (H : Heap) : Data → Vec → Prop
  | .nil, v => ∀ k, rd W v k = some false
  | .cons a b, v => ∃ j p, H[j]? = some p ∧ (∀ k, rd W v k = some (decide (k = j))) ∧
      Den W H a p.1 ∧ Den W H b p.2

theorem Den.mono {W W' : List Bool} {H H' : Heap} (hW : W <+: W') (hH : H <+: H') {x : Data} :
    ∀ {v : Vec}, Den W H x v → Den W' H' x v := by
  induction x with
  | nil => intro v h k; exact prefix_get hW (h k)
  | cons a b iha ihb =>
    rintro v ⟨j, p, h1, h2, h3, h4⟩
    refine ⟨j, p, ?_, fun k => prefix_get hW (h2 k), iha h3, ihb h4⟩
    obtain ⟨T, rfl⟩ := hH
    have : j < H.length := by
      by_contra hc
      rw [List.getElem?_eq_none (by omega)] at h1
      simp at h1
    rw [List.getElem?_append_left this, h1]

theorem Den.ext {W : List Bool} {H : Heap} {x : Data} {v v' : Vec} (h : Den W H x v)
    (hv : ∀ k, rd W v' k = rd W v k) : Den W H x v' := by
  cases x with
  | nil => intro k; rw [hv, h k]
  | cons a b =>
    obtain ⟨j, p, h1, h2, h3⟩ := h
    exact ⟨j, p, h1, fun k => by rw [hv, h2 k], h3⟩

/-- The wires of a denoting vector have values, and they are false outside the heap. -/
theorem Den.values {W : List Bool} {H : Heap} {x : Data} {v : Vec} (h : Den W H x v) :
    ∃ z : ℕ → Bool, (∀ k, rd W v k = some (z k)) ∧ (∀ k, H.length ≤ k → z k = false) ∧
      ((∃ k, z k = true) ↔ x ≠ .nil) := by
  cases x with
  | nil => exact ⟨fun _ => false, h, fun _ _ => rfl, by simp⟩
  | cons a b =>
    obtain ⟨j, p, h1, h2, h3⟩ := h
    refine ⟨fun k => decide (k = j), h2, fun k hk => ?_, by simp⟩
    have : j < H.length := by
      by_contra hc
      rw [List.getElem?_eq_none (by omega)] at h1
      simp at h1
    simp; omega

/-- Selecting the first or second components of the node that `v` points to. -/
def pick (b : ℕ) (G : Gates) (v : Vec) (Hs : List Vec) : Gates × Vec :=
  mapOr b G ((List.range Hs.length).map fun k => (List.range Hs.length).map fun j =>
    (v.getD j 0, (Hs.getD j []).getD k 0))

/-- A wire that says that the tree is not `nil`. -/
def nonnil (b : ℕ) (G : Gates) (n : ℕ) (v : Vec) : Gates × ℕ :=
  orAnd b G ((List.range n).map fun j => (v.getD j 0, v.getD j 0))

/-- `v` if wire `c` is true, otherwise `v'`. -/
def mux (b : ℕ) (G : Gates) (n c : ℕ) (v v' : Vec) : Gates × Vec :=
  mapOr b (G ++ [(c, c)]) ((List.range n).map fun k => [(c, v.getD k 0), (b + G.length, v'.getD k 0)])

/-- The entries of a vector of outputs. -/
theorem rd_of_forall₂ {W : List Bool} (h0 : W[0]? = some false) {out : Vec} {n : ℕ} {z : ℕ → Bool}
    (h : List.Forall₂ (fun w z => W[w]? = some z) out ((List.range n).map z))
    (hz : ∀ k, n ≤ k → z k = false) (k : ℕ) : rd W out k = some (z k) := by
  have hlen : out.length = n := by simpa using h.length_eq
  by_cases hk : k < n
  · have := (List.forall₂_iff_get.1 h).2 k (by omega) (by simpa using hk)
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range] at this
    rw [rd, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (l := out) (i := k) (by omega),
      Option.getD_some, this]
  · rw [rd, List.getD_eq_default _ _ (by omega), h0, hz k (by omega)]

theorem pick_prefix (b : ℕ) (G : Gates) (v : Vec) (Hs : List Vec) : G <+: (pick b G v Hs).1 :=
  mapOr_prefix _ _ _

theorem mux_prefix (b : ℕ) (G : Gates) (n c : ℕ) (v v' : Vec) : G <+: (mux b G n c v v').1 :=
  (List.prefix_append G _).trans (mapOr_prefix _ _ _)

theorem nonnil_prefix (b : ℕ) (G : Gates) (n : ℕ) (v : Vec) : G <+: (nonnil b G n v).1 :=
  orAnd_prefix _ _ _

section Spec

variable {b : ℕ} {W₀ : List Bool} (hb : W₀.length = b) (h0 : W₀[0]? = some false)
include hb h0

theorem pick_spec {G : Gates} {H : Heap} {x : Data} {v : Vec} (sel : Vec × Vec → Vec)
    (selD : Data → Data) (hnil : selD .nil = .nil)
    (hsel : ∀ a b p, Den (run W₀ G) H a p.1 → Den (run W₀ G) H b p.2 →
      Den (run W₀ G) H (selD (.cons a b)) (sel p))
    (h : Den (run W₀ G) H x v) :
    Den (run W₀ (pick b G v (H.map sel)).1) H (selD x) (pick b G v (H.map sel)).2 := by
  have hG := run_mono (W₀ := W₀) (pick_prefix b G v (H.map sel))
  have h0' : (run W₀ G)[0]? = some false := prefix_get (prefix_run _ _) h0
  -- it is enough to give the values of the output wires
  suffices hs : ∃ (u : Vec) (z : ℕ → Bool), Den (run W₀ G) H (selD x) u ∧
      (∀ k, rd (run W₀ G) u k = some (z k)) ∧ (∀ k, H.length ≤ k → z k = false) ∧
      ∀ k, ∃ zs, List.Forall₂ (Stab (run W₀ G)) ((List.range H.length).map fun j =>
        (v.getD j 0, ((H.map sel).getD j []).getD k 0)) zs ∧ z k = zs.any _root_.id by
    obtain ⟨u, z, hu, hz, hz', hk⟩ := hs
    have := mapOr_spec hb h0 ((List.range (H.map sel).length).map fun k =>
      (List.range (H.map sel).length).map fun j => (v.getD j 0, ((H.map sel).getD j []).getD k 0)) G
      ((List.range H.length).map z) (by
        rw [List.length_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
        intro k _
        exact hk k)
    refine (hu.mono hG (List.prefix_refl _)).ext fun k => ?_
    rw [show rd _ u k = some (z k) from prefix_get hG (hz k)]
    exact rd_of_forall₂ (prefix_get (prefix_run _ _) h0) this hz' k
  cases x with
  | nil =>
    rw [hnil]
    refine ⟨[], fun _ => false, fun k => by simpa [rd] using h0', fun k => by simpa [rd] using h0',
      fun _ _ => rfl, fun k => ⟨(List.range H.length).map fun _ => false, ?_, by simp⟩⟩
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    exact fun j _ => stab_of_left _ (h j)
  | cons a c =>
    obtain ⟨j, p, h1, h2, h3, h4⟩ := h
    have hd := hsel a c p h3 h4
    obtain ⟨z, hz, hz', _⟩ := hd.values
    have hj : j < H.length := by
      by_contra hc
      rw [List.getElem?_eq_none (by omega)] at h1
      simp at h1
    refine ⟨sel p, z, hd, hz, hz', fun k =>
      ⟨(List.range H.length).map fun i => decide (i = j) && z k, ?_, ?_⟩⟩
    · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
      intro i _
      by_cases hi : i = j
      · subst hi
        have e : (H.map sel).getD i [] = sel p := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, h1]; rfl
        rw [e]
        exact stab_of_get (h2 i) (hz k)
      · have := h2 i
        simp only [hi, decide_false] at this ⊢
        exact stab_of_left _ this
    · rw [Bool.eq_iff_iff]
      simp only [List.any_map, List.any_eq_true, List.mem_range, Function.comp, _root_.id,
        Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨fun h => ⟨j, hj, rfl, h⟩, fun ⟨_, _, _, h⟩ => h⟩

theorem nonnil_spec {G : Gates} {H : Heap} {x : Data} {v : Vec} (h : Den (run W₀ G) H x v) :
    (run W₀ (nonnil b G H.length v).1)[(nonnil b G H.length v).2]? = some (decide (x ≠ .nil)) := by
  obtain ⟨z, hz, hz', hx⟩ := h.values
  have := orAnd_spec hb h0 (G := G) (ps := (List.range H.length).map fun j => (v.getD j 0, v.getD j 0))
    (zs := (List.range H.length).map fun j => z j && z j) (by
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
      exact fun j _ => stab_of_get (hz j) (hz j))
  rw [nonnil, this]
  congr 1
  rw [Bool.eq_iff_iff, decide_eq_true_eq, ← hx]
  simp only [List.any_map, List.any_eq_true, List.mem_range, Function.comp, _root_.id, Bool.and_self]
  constructor
  · rintro ⟨k, _, h⟩; exact ⟨k, h⟩
  · rintro ⟨k, h⟩
    refine ⟨k, ?_, h⟩
    by_contra hc
    rw [hz' k (by omega)] at h
    simp at h

theorem mux_spec {G : Gates} {H : Heap} {x : Data} {c : ℕ} {t : Bool} {v v' : Vec}
    (hc : (run W₀ G)[c]? = some t) (h : Den (run W₀ G) H x (if t then v else v')) :
    Den (run W₀ (mux b G H.length c v v').1) H x (mux b G H.length c v v').2 := by
  have hG := run_mono (W₀ := W₀) (mux_prefix b G H.length c v v')
  have h1 : run W₀ G <+: run W₀ (G ++ [(c, c)]) := run_mono (List.prefix_append _ _)
  have hn : (run W₀ (G ++ [(c, c)]))[b + G.length]? = some (!t) := by
    have hl : (run W₀ G).length = b + G.length := by rw [run_length, hb]
    rw [run_append]
    generalize run W₀ G = W at *
    have e : nand W (c, c) = !t := by simp [nand, List.getD_eq_getElem?_getD, hc]
    simp only [run, List.foldl_cons, List.foldl_nil, e, ← hl]
    simp
  obtain ⟨z, hz, hz', _⟩ := h.values
  have := mapOr_spec hb h0 ((List.range H.length).map fun k =>
    [(c, v.getD k 0), (b + G.length, v'.getD k 0)]) (G ++ [(c, c)]) ((List.range H.length).map z) (by
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
      intro k _
      cases t with
      | true =>
        have h2 := stab_of_get (prefix_get h1 hc) (prefix_get h1 (hz k))
        have h3 := stab_of_left (v'.getD k 0) hn
        exact ⟨[true && z k, false], List.Forall₂.cons h2 (List.Forall₂.cons h3 List.Forall₂.nil),
          by simp⟩
      | false =>
        have h2 := stab_of_left (v.getD k 0) (prefix_get h1 hc)
        have h3 := stab_of_get hn (prefix_get h1 (hz k))
        exact ⟨[false, !false && z k], List.Forall₂.cons h2 (List.Forall₂.cons h3 List.Forall₂.nil),
          by simp⟩)
  refine (h.mono hG (List.prefix_refl _)).ext fun k => ?_
  rw [show rd _ (if t then v else v') k = some (z k) from prefix_get hG (hz k)]
  exact rd_of_forall₂ (prefix_get (prefix_run _ _) h0) this hz' k

end Spec

end Staleness
