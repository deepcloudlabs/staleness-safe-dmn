import Staleness.Symbolic

/-!
# The symbolic execution runs in polynomial time
-/

namespace Staleness

/-- All wire numbers are at most `X`. -/
def GSmall (X : ℕ) (G : Gates) : Prop := ∀ g ∈ G, g.1 ≤ X ∧ g.2 ≤ X

/-- At most `Y` entries, all at most `X`. -/
def VSmall (X Y : ℕ) (v : Vec) : Prop := v.length ≤ Y ∧ ∀ w ∈ v, w ≤ X

theorem GSmall.mono {X X' G} (h : GSmall X G) (hX : X ≤ X') : GSmall X' G :=
  fun g hg => ⟨(h g hg).1.trans hX, (h g hg).2.trans hX⟩

theorem VSmall.mono {X X' Y Y' v} (h : VSmall X Y v) (hX : X ≤ X') (hY : Y ≤ Y') : VSmall X' Y' v :=
  ⟨h.1.trans hY, fun w hw => (h.2 w hw).trans hX⟩

theorem VSmall.getD {X Y v} (h : VSmall X Y v) (k : ℕ) : v.getD k 0 ≤ X := by
  rw [List.getD_eq_getElem?_getD]
  cases hk : v[k]? with
  | none => simp
  | some w => exact h.2 w (List.mem_of_getElem? hk)

theorem orAnd_small {b X : ℕ} (ps : List (ℕ × ℕ)) : ∀ (G : Gates) (a : ℕ), GSmall X G → GSmall X ps →
    a ≤ X → b + G.length + 3 * ps.length ≤ X →
    let r := ps.foldl (fun (s : Gates × ℕ) p =>
      (s.1 ++ [(s.2, s.2), p, (b + s.1.length, b + s.1.length + 1)], b + s.1.length + 2)) (G, a)
    GSmall X r.1 ∧ r.2 ≤ X ∧ r.1.length = G.length + 3 * ps.length := by
  induction ps with
  | nil => intro G a h _ ha _; exact ⟨h, ha, rfl⟩
  | cons p ps ih =>
    intro G a h hp ha hX
    simp only [List.length_cons] at hX
    have h1 := ih (G ++ [(a, a), p, (b + G.length, b + G.length + 1)]) (b + G.length + 2) (by
      intro g hg
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with hg | rfl | rfl | rfl
      · exact h g hg
      · exact ⟨ha, ha⟩
      · exact hp _ (by simp)
      · exact ⟨by simp only; omega, by simp only; omega⟩) (fun g hg => hp g (by simp [hg])) (by omega)
      (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
    refine ⟨h1.1, h1.2.1, ?_⟩
    have := h1.2.2
    simp only [List.length_append, List.length_cons, List.length_nil] at this
    simp only [List.foldl_cons, List.length_cons]
    omega

/-- Total number of pairs. -/
def total (pss : List (List (ℕ × ℕ))) : ℕ := (pss.map List.length).sum

theorem mapOr_small {b X : ℕ} (pss : List (List (ℕ × ℕ))) : ∀ (G : Gates), GSmall X G →
    (∀ ps ∈ pss, GSmall X ps) → b + G.length + 3 * total pss ≤ X →
    GSmall X (mapOr b G pss).1 ∧ VSmall X pss.length (mapOr b G pss).2 ∧
      (mapOr b G pss).1.length = G.length + 3 * total pss := by
  induction pss with
  | nil => intro G h _ _; exact ⟨h, ⟨le_rfl, by simp [mapOr]⟩, rfl⟩
  | cons ps pss ih =>
    intro G h hp hX
    simp only [total, List.map_cons, List.sum_cons] at hX
    obtain ⟨h1, h2, h3⟩ := orAnd_small (b := b) ps G 0 h (hp ps (by simp)) (by omega) (by omega)
    obtain ⟨h4, h5, h6⟩ := ih (orAnd b G ps).1 h1 (fun qs hq => hp qs (by simp [hq])) (by
      simp only [orAnd, h3, total]; omega)
    refine ⟨h4, ⟨by simp [mapOr, mapOr_length], ?_⟩, ?_⟩
    · intro w hw
      simp only [mapOr, List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact h2
      · exact h5.2 w hw
    · simp only [mapOr, h6]
      simp only [orAnd, h3, total, List.map_cons, List.sum_cons]
      omega

/-- The state is small: `X` bounds the wires, `Y` the heap and the vectors. -/
structure Bd (b X Y : ℕ) (s : St) : Prop where
  wires : b + s.1.length + 2 ≤ X
  gates : GSmall X s.1
  heap : s.2.1.length ≤ Y
  nodes : ∀ p ∈ s.2.1, VSmall X Y p.1 ∧ VSmall X Y p.2
  vec : VSmall X Y s.2.2

theorem Bd.mono {b X X' Y Y' s} (h : Bd b X Y s) (hX : X ≤ X') (hY : Y ≤ Y') : Bd b X' Y' s :=
  ⟨h.wires.trans hX, h.gates.mono hX, h.heap.trans hY,
    fun p hp => ⟨(h.nodes p hp).1.mono hX hY, (h.nodes p hp).2.mono hX hY⟩, h.vec.mono hX hY⟩

theorem Bd.withVec {b X Y s} (h : Bd b X Y s) {v : Vec} (hv : VSmall X Y v) :
    Bd b X Y (s.1, (s.2.1, v)) := ⟨h.wires, h.gates, h.heap, h.nodes, hv⟩

theorem total_map_range (n m : ℕ) (f : ℕ → List (ℕ × ℕ)) (h : ∀ k, (f k).length = m) :
    total ((List.range n).map f) = n * m := by
  simp [total, List.map_map, Function.comp_def, h]

theorem pick_bd {b X Y : ℕ} {s : St} (h : Bd b X Y s) (sel : Vec × Vec → Vec)
    (hsel : ∀ p, sel p = p.1 ∨ sel p = p.2) :
    Bd b (X + 3 * (Y * Y)) Y ((pick b s.1 s.2.2 (s.2.1.map sel)).1,
      (s.2.1, (pick b s.1 s.2.2 (s.2.1.map sel)).2)) := by
  have hsel' : ∀ j k, ((s.2.1.map sel).getD j []).getD k 0 ≤ X := by
    intro j k
    rw [List.getD_eq_getElem?_getD (l := s.2.1.map sel), List.getElem?_map]
    cases hj : s.2.1[j]? with
    | none => simp
    | some p =>
      have hp := h.nodes p (List.mem_of_getElem? hj)
      simp only [Option.map_some, Option.getD_some]
      rcases hsel p with e | e <;> rw [e]
      · exact hp.1.getD k
      · exact hp.2.getD k
  have ht : total ((List.range (s.2.1.map sel).length).map fun k =>
      (List.range (s.2.1.map sel).length).map fun j =>
        (s.2.2.getD j 0, ((s.2.1.map sel).getD j []).getD k 0)) = s.2.1.length * s.2.1.length := by
    rw [total_map_range _ s.2.1.length _ (by simp), List.length_map]
  have hY : s.2.1.length * s.2.1.length ≤ Y * Y := Nat.mul_le_mul h.heap h.heap
  have hw := h.wires
  obtain ⟨h1, h2, h3⟩ := mapOr_small (b := b) (X := X + 3 * (Y * Y))
    ((List.range (s.2.1.map sel).length).map fun k =>
      (List.range (s.2.1.map sel).length).map fun j =>
        (s.2.2.getD j 0, ((s.2.1.map sel).getD j []).getD k 0)) s.1
    (h.gates.mono (by omega)) (by
      intro ps hps g hg
      obtain ⟨k, _, rfl⟩ := List.mem_map.1 hps
      obtain ⟨j, _, rfl⟩ := List.mem_map.1 hg
      exact ⟨(h.vec.getD j).trans (by omega), (hsel' j k).trans (by omega)⟩) (by rw [ht]; omega)
  refine ⟨?_, h1, h.heap, fun p hp => ⟨(h.nodes p hp).1.mono (by omega) le_rfl,
    (h.nodes p hp).2.mono (by omega) le_rfl⟩, h2.mono le_rfl (by simpa using h.heap)⟩
  simp only [pick, h3, ht]; omega

theorem nonnil_bd {b X Y : ℕ} {s : St} (h : Bd b X Y s) {n : ℕ} (hn : n ≤ Y) {v : Vec}
    (hv : VSmall X Y v) : Bd b (X + 3 * Y) Y ((nonnil b s.1 n v).1, s.2) ∧
      (nonnil b s.1 n v).2 ≤ X + 3 * Y := by
  have hw := h.wires
  obtain ⟨h1, h2, h3⟩ := orAnd_small (b := b) (X := X + 3 * Y)
    ((List.range n).map fun j => (v.getD j 0, v.getD j 0)) s.1 0 (h.gates.mono (by omega)) (by
      intro g hg
      obtain ⟨j, _, rfl⟩ := List.mem_map.1 hg
      exact ⟨(hv.getD j).trans (by omega), (hv.getD j).trans (by omega)⟩) (by omega) (by
      simp only [List.length_map, List.length_range]; omega)
  simp only [List.length_map, List.length_range] at h3
  refine ⟨⟨?_, h1, h.heap, fun p hp => ⟨(h.nodes p hp).1.mono (by omega) le_rfl,
    (h.nodes p hp).2.mono (by omega) le_rfl⟩, h.vec.mono (by omega) le_rfl⟩, h2⟩
  simp only [nonnil, orAnd, h3]; omega

theorem mux_bd {b X Y : ℕ} {s : St} (h : Bd b X Y s) {n c : ℕ} (hn : n ≤ Y) (hc : c ≤ X) {v v' : Vec}
    (hv : VSmall X Y v) (hv' : VSmall X Y v') :
    Bd b (X + (6 * Y + 1)) Y ((mux b s.1 n c v v').1, (s.2.1, (mux b s.1 n c v v').2)) := by
  have hw := h.wires
  have ht : total ((List.range n).map fun k => [(c, v.getD k 0), (b + s.1.length, v'.getD k 0)]) =
      n * 2 := total_map_range _ 2 _ (by simp)
  obtain ⟨h1, h2, h3⟩ := mapOr_small (b := b) (X := X + (6 * Y + 1))
    ((List.range n).map fun k => [(c, v.getD k 0), (b + s.1.length, v'.getD k 0)])
    (s.1 ++ [(c, c)]) (by
      intro g hg
      rcases List.mem_append.1 hg with hg | hg
      · exact h.gates.mono (by omega) g hg
      · obtain rfl : g = (c, c) := by simpa using hg
        exact ⟨hc.trans (by omega), hc.trans (by omega)⟩) (by
      intro ps hps g hg
      obtain ⟨k, _, rfl⟩ := List.mem_map.1 hps
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact ⟨hc.trans (by omega), (hv.getD k).trans (by omega)⟩
      · exact ⟨by simp only; omega, (hv'.getD k).trans (by omega)⟩) (by
      rw [ht]; simp only [List.length_append, List.length_singleton]; omega)
  refine ⟨?_, h1, h.heap, fun p hp => ⟨(h.nodes p hp).1.mono (by omega) le_rfl,
    (h.nodes p hp).2.mono (by omega) le_rfl⟩, h2.mono le_rfl (by simpa using hn)⟩
  simp only [mux, h3, ht, List.length_append, List.length_singleton]; omega

/-- Growth of the heap. -/
def cH (N : ℕ) : Prog → ℕ
  | .cons p q => cH N p + cH N q + 1
  | .comp p q => cH N q + cH N p
  | .ite c p q => cH N c + cH N p + cH N q
  | .loop p => N * cH N p
  | _ => 0

/-- Growth of the number of wires in one unrolled iteration. -/
def stepW (Z w : ℕ) : ℕ := 3 * (Z * Z) + 3 * Z + w + (6 * Z + 1)

/-- Growth of the number of wires. -/
def cW (N : ℕ) : Prog → ℕ → ℕ
  | .id, _ => 0
  | .nil, _ => 0
  | .hd, Y => 3 * (Y * Y)
  | .tl, Y => 3 * (Y * Y)
  | .cons p q, Y => cW N p Y + cW N q (Y + cH N p)
  | .comp p q, Y => cW N q Y + cW N p (Y + cH N q)
  | .ite c p q, Y => cW N c Y + cW N p (Y + cH N c) + cW N q (Y + cH N c + cH N p) +
      3 * (Y + cH N c + cH N p + cH N q) + (6 * (Y + cH N c + cH N p + cH N q) + 1)
  | .loop p, Y => N * stepW (Y + N * cH N p) (cW N p (Y + N * cH N p))

theorem cW_mono (N : ℕ) (p : Prog) : ∀ {Y Y'}, Y ≤ Y' → cW N p Y ≤ cW N p Y' := by
  induction p with
  | id => intro _ _ _; exact le_rfl
  | nil => intro _ _ _; exact le_rfl
  | hd => intro _ _ h; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul h h)
  | tl => intro _ _ h; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul h h)
  | cons p q hp hq => intro _ _ h; exact Nat.add_le_add (hp h) (hq (by omega))
  | comp p q hp hq => intro _ _ h; exact Nat.add_le_add (hq h) (hp (by omega))
  | ite c p q hc hp hq =>
    intro Y Y' h
    have h1 := hc h
    have h2 := hp (Y := Y + cH N c) (Y' := Y' + cH N c) (by omega)
    have h3 := hq (Y := Y + cH N c + cH N p) (Y' := Y' + cH N c + cH N p) (by omega)
    simp only [cW]; omega
  | loop p hp =>
    intro Y Y' h
    refine Nat.mul_le_mul_left _ ?_
    have h1 := hp (Y := Y + N * cH N p) (Y' := Y' + N * cH N p) (by omega)
    have h2 : (Y + N * cH N p) * (Y + N * cH N p) ≤ (Y' + N * cH N p) * (Y' + N * cH N p) :=
      Nat.mul_le_mul (by omega) (by omega)
    simp only [stepW]; omega

theorem loopStep_bd {b X Y w c : ℕ} {f : St → St} {s : St} (h : Bd b X Y s)
    (hf : ∀ {X s}, Bd b X Y s → Bd b (X + w) (Y + c) (f s)) :
    Bd b (X + stepW (Y + c) w) (Y + c) (loopStep b f s) := by
  have hY : Y * Y ≤ (Y + c) * (Y + c) := Nat.mul_le_mul (by omega) (by omega)
  have h1 := pick_bd h Prod.fst fun p => Or.inl rfl
  have h1' : Bd b (X + 3 * (Y * Y)) Y ((pick b s.1 s.2.2 (s.2.1.map Prod.fst)).1, s.2) :=
    h1.withVec (h.vec.mono (by omega) le_rfl)
  obtain ⟨h2, h3⟩ := nonnil_bd h1' h.heap h1.vec
  have h4 := hf h2
  have h5 := mux_bd h4 h4.heap (h3.trans (Nat.le_add_right _ w)) h4.vec
    (h.vec.mono (X' := X + 3 * (Y * Y) + 3 * Y + w) (by omega) (Nat.le_add_right _ _))
  exact h5.mono (by simp only [stepW]; omega) le_rfl

theorem loop_bd {b X Y w c : ℕ} {f : St → St} {s : St} (N : ℕ) (h : Bd b X Y s)
    (hf : ∀ {X Y' s}, Y' ≤ Y + N * c → Bd b X Y' s → Bd b (X + w) (Y' + c) (f s)) :
    ∀ j ≤ N, Bd b (X + j * stepW (Y + N * c) w) (Y + j * c) ((loopStep b f)^[j] s) := by
  intro j
  induction j with
  | zero => intro _; simpa using h
  | succ j ih =>
    intro hj
    have hjc : (j + 1) * c ≤ N * c := Nat.mul_le_mul_right _ hj
    have e : (j + 1) * c = j * c + c := by ring
    rw [Function.iterate_succ_apply']
    have h1 := loopStep_bd (w := w) (c := c) (ih (by omega)) fun h => hf (by omega) h
    refine h1.mono ?_ (by omega)
    have h2 : (Y + j * c + c) * (Y + j * c + c) ≤ (Y + N * c) * (Y + N * c) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h3 : stepW (Y + j * c + c) w ≤ stepW (Y + N * c) w := by simp only [stepW]; omega
    have : (j + 1) * stepW (Y + N * c) w = j * stepW (Y + N * c) w + stepW (Y + N * c) w := by ring
    omega

theorem sym_bd (b N : ℕ) (p : Prog) : ∀ {X Y s}, Bd b X Y s →
    Bd b (X + cW N p Y) (Y + cH N p) (sym b N p s) := by
  induction p with
  | id => intro X Y s h; exact h
  | nil => intro X Y s h; exact h.withVec ⟨by simp, by simp⟩
  | hd => intro X Y s h; exact pick_bd h Prod.fst fun p => Or.inl rfl
  | tl => intro X Y s h; exact pick_bd h Prod.snd fun p => Or.inr rfl
  | cons p q hp hq =>
    intro X Y s h
    have h1 := hp h
    have h2 := hq (h1.withVec (h.vec.mono (by omega) (by omega)))
    simp only [sym, cW, cH]
    set r := sym b N p s
    set t := sym b N q (r.1, (r.2.1, s.2.2))
    have hh := h2.heap
    have hw := h2.wires
    refine ⟨by simp only; omega, h2.gates.mono (by omega), ?_, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_singleton]; omega
    · intro n hn
      rcases List.mem_append.1 hn with hn | hn
      · exact ⟨(h2.nodes n hn).1.mono (by omega) (by omega), (h2.nodes n hn).2.mono (by omega) (by omega)⟩
      · obtain rfl : n = (r.2.2, t.2.2) := by simpa using hn
        exact ⟨h1.vec.mono (by omega) (by omega), h2.vec.mono (by omega) (by omega)⟩
    · simp only [oneAt, List.length_append, List.length_replicate, List.length_singleton]; omega
    · intro w hw'
      simp only [oneAt, List.mem_append, List.mem_replicate, List.mem_singleton] at hw'
      omega
  | comp p q hp hq =>
    intro X Y s h
    exact (hp (hq h)).mono (by simp only [cW]; omega) (by simp only [cH]; omega)
  | ite c p q hc hp hq =>
    intro X Y s h
    have h1 := hc h
    have h2 := hp (h1.withVec (h.vec.mono (by omega) (by omega)))
    have h3 := hq (h2.withVec (h.vec.mono (by omega) (by omega)))
    simp only [sym, cW, cH]
    set r := sym b N c s
    set t := sym b N p (r.1, (r.2.1, s.2.2))
    set u := sym b N q (t.1, (t.2.1, s.2.2))
    obtain ⟨h4, h5⟩ := nonnil_bd h3 h3.heap (h1.vec.mono (by omega) (by omega))
    have h6 := mux_bd h4 h4.heap h5 (h2.vec.mono (by omega) (by omega)) h4.vec
    exact h6.mono (by omega) (by omega)
  | loop p hp =>
    intro X Y s h
    exact loop_bd (w := cW N p (Y + N * cH N p)) (c := cH N p) N h
      (fun hY h => (hp h).mono (Nat.add_le_add_left (cW_mono N p hY) _) le_rfl) N le_rfl

/-! ### Sizes -/

theorem VSmall.sz {X Y v} (h : VSmall X Y v) : sz v ≤ Y * (2 * X + 2) + 1 := by
  refine (sz_list_le v (2 * X + 1) fun w hw => ?_).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ h.1) 1)
  have := h.2 w hw
  rw [sz_nat]; omega

theorem GSmall.sz {X n G} (h : GSmall X G) (hn : G.length ≤ n) : sz G ≤ n * (4 * X + 4) + 1 := by
  refine (sz_list_le G (4 * X + 3) fun g hg => ?_).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hn) 1)
  obtain ⟨a, b⟩ := g
  have := h _ hg
  simp only [sz_prod, sz_nat] at *; omega

/-- Bound for the size of a small state. -/
def stSize (X Y : ℕ) : ℕ :=
  (X * (4 * X + 4) + 1) + ((Y * (2 * (Y * (2 * X + 2) + 1) + 2) + 1) + (Y * (2 * X + 2) + 1) + 1) + 1

theorem Bd.sz {b X Y s} (h : Bd b X Y s) : sz s ≤ stSize X Y := by
  have h1 := h.gates.sz (n := X) (by have := h.wires; omega)
  have h2 := h.vec.sz
  have h3 : Staleness.sz s.2.1 ≤ Y * (2 * (Y * (2 * X + 2) + 1) + 2) + 1 := by
    refine (sz_list_le s.2.1 (2 * (Y * (2 * X + 2) + 1) + 1) fun p hp => ?_).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ h.heap) 1)
    obtain ⟨u, v⟩ := p
    have h4 := (h.nodes _ hp).1.sz
    have h5 := (h.nodes _ hp).2.sz
    simp only [sz_prod] at *; omega
  obtain ⟨G, H, v⟩ := s
  simp only [sz_prod, stSize] at *; omega

theorem nat_lt_sz (n : ℕ) : n < sz n := by rw [sz_nat]; omega

theorem vsmall_sz (v : Vec) : VSmall (sz v) (sz v) v :=
  ⟨(length_lt_sz v).le, fun w hw => (nat_lt_sz w).le.trans (sz_le_of_mem hw).le⟩

theorem gsmall_sz (G : Gates) : GSmall (sz G) G := by
  rintro ⟨a, b⟩ hg
  have := sz_le_of_mem hg
  simp only [sz_prod, sz_nat] at *; omega

/-- Every state is small in terms of its size. -/
theorem bd_self (b : ℕ) (s : St) : Bd b (b + sz s + 2) (sz s) s := by
  obtain ⟨G, H, v⟩ := s
  have h1 := length_lt_sz G
  have h2 := length_lt_sz H
  have h3 := vsmall_sz v
  simp only [sz_prod]
  refine ⟨by simp only; omega, (gsmall_sz G).mono (by omega), by simp only; omega, ?_,
    h3.mono (by omega) (by omega)⟩
  rintro ⟨p, q⟩ hp
  have := sz_le_of_mem hp
  simp only [sz_prod] at this
  exact ⟨(vsmall_sz p).mono (by omega) (by omega), (vsmall_sz q).mono (by omega) (by omega)⟩

/-! ### Polynomial time -/

namespace PolyTime

variable {α : Type} [Enc α]

theorem total_le (pss : List (List (ℕ × ℕ))) : Staleness.total pss ≤ sz pss := by
  induction pss with
  | nil => simp [Staleness.total]
  | cons ps pss ih =>
    have := length_lt_sz ps
    simp only [Staleness.total, List.map_cons, List.sum_cons, sz_cons] at *; omega

@[fun_prop]
theorem orAnd {b : α → ℕ} {G : α → Gates} {ps : α → List (ℕ × ℕ)} (hb : PolyTime b)
    (hG : PolyTime G) (hp : PolyTime ps) : PolyTime fun a => orAnd (b a) (G a) (ps a) := by
  let X : α → ℕ := fun a => sz (b a) + sz (G a) + 3 * sz (ps a)
  have hX : PolySize X := (hb.size.add hG.size).add ((PolySize.const 3).mul hp.size)
  refine foldl (h := fun a (s : Gates × ℕ) p =>
      (s.1 ++ [(s.2, s.2), p, (b a + s.1.length, b a + s.1.length + 1)], b a + s.1.length + 2))
    hp (by fun_prop) ?_ (S := fun a => (X a * (4 * X a + 4) + 1) + (2 * X a + 1) + 1)
    ((((hX.mul (((PolySize.const 4).mul hX).add (PolySize.const 4))).add (PolySize.const 1)).add
      (((PolySize.const 2).mul hX).add (PolySize.const 1))).add (PolySize.const 1)) ?_
  · have hb' : PolyTime fun p : (ℕ × ℕ) × (α × (Gates × ℕ)) => b p.2.1 :=
      hb.comp (f := fun p : (ℕ × ℕ) × (α × (Gates × ℕ)) => p.2.1) (by fun_prop)
    exact pair (append (by fun_prop) (cons (by fun_prop) (cons (by fun_prop) (cons
      (pair (add hb' (by fun_prop)) (succ (add hb' (by fun_prop)))) (by fun_prop)))))
      (succ (succ (add hb' (by fun_prop))))
  · intro a l hl
    have h1 := nat_lt_sz (b a)
    have h2 := length_lt_sz (G a)
    have h3 := hl.length_le.trans (length_lt_sz (ps a)).le
    obtain ⟨h4, h5, h6⟩ := orAnd_small (b := b a) (X := X a) l (G a) 0
      ((gsmall_sz _).mono (by simp only [X]; omega))
      (fun g hg => ((gsmall_sz (ps a)).mono (by simp only [X]; omega)) g (hl.subset hg))
      (Nat.zero_le _) (by simp only [X]; omega)
    have h7 := h4.sz (n := X a) (by rw [h6]; simp only [X]; omega)
    set r := l.foldl _ (G a, 0)
    obtain ⟨r1, r2⟩ := r
    simp only [sz_prod, sz_nat] at *; omega

theorem mapOr_foldl (b : ℕ) (pss : List (List (ℕ × ℕ))) : ∀ (G : Gates) (o : Vec),
    pss.foldl (fun (s : Gates × Vec) ps =>
      ((Staleness.orAnd b s.1 ps).1, s.2 ++ [(Staleness.orAnd b s.1 ps).2])) (G, o) =
    ((Staleness.mapOr b G pss).1, o ++ (Staleness.mapOr b G pss).2) := by
  induction pss with
  | nil => intro G o; simp [Staleness.mapOr]
  | cons ps pss ih => intro G o; simp [Staleness.mapOr, ih]

@[fun_prop]
theorem mapOr {b : α → ℕ} {G : α → Gates} {pss : α → List (List (ℕ × ℕ))} (hb : PolyTime b)
    (hG : PolyTime G) (hp : PolyTime pss) : PolyTime fun a => mapOr (b a) (G a) (pss a) := by
  let X : α → ℕ := fun a => sz (b a) + sz (G a) + 3 * sz (pss a)
  have hX : PolySize X := (hb.size.add hG.size).add ((PolySize.const 3).mul hp.size)
  have hb' : PolyTime fun p : List (ℕ × ℕ) × (α × (Gates × Vec)) => b p.2.1 :=
    hb.comp (f := fun p : List (ℕ × ℕ) × (α × (Gates × Vec)) => p.2.1) (by fun_prop)
  have hor : PolyTime fun p : List (ℕ × ℕ) × (α × (Gates × Vec)) =>
      Staleness.orAnd (b p.2.1) p.2.2.1 p.1 := orAnd hb' (by fun_prop) (by fun_prop)
  have := foldl (g := fun a => (G a, ([] : Vec))) (h := fun a (s : Gates × Vec) ps =>
      ((Staleness.orAnd (b a) s.1 ps).1, s.2 ++ [(Staleness.orAnd (b a) s.1 ps).2]))
    hp (by fun_prop) (pair (fst hor) (append (by fun_prop) (cons (snd hor) (by fun_prop))))
    (S := fun a => (X a * (4 * X a + 4) + 1) + (X a * (2 * X a + 2) + 1) + 1)
    ((((hX.mul (((PolySize.const 4).mul hX).add (PolySize.const 4))).add (PolySize.const 1)).add
      ((hX.mul (((PolySize.const 2).mul hX).add (PolySize.const 2))).add (PolySize.const 1))).add
        (PolySize.const 1)) (by
      intro a l hl
      rw [mapOr_foldl, List.nil_append]
      have h1 := nat_lt_sz (b a)
      have h2 := length_lt_sz (G a)
      have h3 := (total_le l).trans (sz_le_of_sublist hl.sublist)
      have h8 := hl.length_le.trans (length_lt_sz (pss a)).le
      obtain ⟨h4, h5, h6⟩ := mapOr_small (b := b a) (X := X a) l (G a)
        ((gsmall_sz _).mono (by simp only [X]; omega))
        (fun qs hq => ((gsmall_sz qs).mono (by
          have := sz_le_of_mem (hl.subset hq); simp only [X]; omega)))
        (by simp only [X]; omega)
      have h7 := h4.sz (n := X a) (by rw [h6]; simp only [X]; omega)
      have h9 := (h5.mono (Y' := X a) le_rfl (by simp only [X]; omega)).sz
      rw [sz_prod]; omega)
  simpa only [mapOr_foldl, List.nil_append] using this

@[fun_prop]
theorem pick {b : α → ℕ} {G : α → Gates} {v : α → Vec} {Hs : α → List Vec} (hb : PolyTime b)
    (hG : PolyTime G) (hv : PolyTime v) (hH : PolyTime Hs) :
    PolyTime fun a => pick (b a) (G a) (v a) (Hs a) := by
  unfold Staleness.pick; fun_prop

@[fun_prop]
theorem nonnil {b : α → ℕ} {G : α → Gates} {n : α → ℕ} {v : α → Vec} (hb : PolyTime b)
    (hG : PolyTime G) (hn : PolyTime n) (hv : PolyTime v) :
    PolyTime fun a => nonnil (b a) (G a) (n a) (v a) := by
  unfold Staleness.nonnil; fun_prop

@[fun_prop]
theorem mux {b : α → ℕ} {G : α → Gates} {n c : α → ℕ} {v v' : α → Vec} (hb : PolyTime b)
    (hG : PolyTime G) (hn : PolyTime n) (hc : PolyTime c) (hv : PolyTime v) (hv' : PolyTime v') :
    PolyTime fun a => mux (b a) (G a) (n a) (c a) (v a) (v' a) := by
  unfold Staleness.mux; fun_prop

theorem cH_size (p : Prog) {N : α → ℕ} (hN : PolySize N) : PolySize fun a => cH (N a) p := by
  induction p with
  | cons p q hp hq => exact (hp.add hq).add (PolySize.const 1)
  | comp p q hp hq => exact hq.add hp
  | ite c p q hc hp hq => exact (hc.add hp).add hq
  | loop p hp => exact hN.mul hp
  | _ => exact PolySize.const 0

theorem stepW_size {Z w : α → ℕ} (hZ : PolySize Z) (hw : PolySize w) :
    PolySize fun a => stepW (Z a) (w a) :=
  ((((PolySize.const 3).mul (hZ.mul hZ)).add ((PolySize.const 3).mul hZ)).add hw).add
    (((PolySize.const 6).mul hZ).add (PolySize.const 1))

theorem cW_size (p : Prog) {N : α → ℕ} (hN : PolySize N) : ∀ {Y : α → ℕ}, PolySize Y →
    PolySize fun a => cW (N a) p (Y a) := by
  induction p with
  | id => intro Y _; exact PolySize.const 0
  | nil => intro Y _; exact PolySize.const 0
  | hd => intro Y hY; exact (PolySize.const 3).mul (hY.mul hY)
  | tl => intro Y hY; exact (PolySize.const 3).mul (hY.mul hY)
  | cons p q hp hq => intro Y hY; exact (hp hY).add (hq (hY.add (cH_size p hN)))
  | comp p q hp hq => intro Y hY; exact (hq hY).add (hp (hY.add (cH_size q hN)))
  | ite c p q hc hp hq =>
    intro Y hY
    have h1 := hY.add (cH_size c hN)
    have h2 := h1.add (cH_size p hN)
    have h3 := h2.add (cH_size q hN)
    exact ((((hc hY).add (hp h1)).add (hq h2)).add ((PolySize.const 3).mul h3)).add
      (((PolySize.const 6).mul h3).add (PolySize.const 1))
  | loop p hp =>
    intro Y hY
    have h1 := hY.add (hN.mul (cH_size p hN))
    exact hN.mul (stepW_size h1 (hp h1))

theorem stSize_size {X Y : α → ℕ} (hX : PolySize X) (hY : PolySize Y) :
    PolySize fun a => stSize (X a) (Y a) := by
  have c := fun n => PolySize.const (α := α) n
  have h1 := (hY.mul (((c 2).mul hX).add (c 2))).add (c 1)
  exact (((hX.mul (((c 4).mul hX).add (c 4))).add (c 1)).add
    ((((hY.mul (((c 2).mul h1).add (c 2))).add (c 1)).add h1).add (c 1))).add (c 1)

/-- The argument of the second part of a program. -/
theorem sym_arg {r : ℕ × (ℕ × St) → St} (hr : PolyTime r) :
    PolyTime fun q : ℕ × (ℕ × St) => ((r q).1, ((r q).2.1, q.2.2.2.2)) := by fun_prop

/-- The last step of the pairing. -/
theorem sym_cons {r t : ℕ × (ℕ × St) → St} (hr : PolyTime r) (ht : PolyTime t) :
    PolyTime fun q : ℕ × (ℕ × St) =>
      ((t q).1, ((t q).2.1 ++ [((r q).2.2, (t q).2.2)], oneAt (t q).2.1.length 1)) := by
  unfold oneAt; fun_prop

/-- The last step of the case distinction. -/
theorem sym_ite {r t u : ℕ × (ℕ × St) → St} (hr : PolyTime r) (ht : PolyTime t) (hu : PolyTime u) :
    PolyTime fun q : ℕ × (ℕ × St) =>
      let d := Staleness.nonnil q.1 (u q).1 (u q).2.1.length (r q).2.2
      let m := Staleness.mux q.1 d.1 (u q).2.1.length d.2 (t q).2.2 (u q).2.2
      (m.1, ((u q).2.1, m.2)) := by
  have hd : PolyTime fun q => Staleness.nonnil q.1 (u q).1 (u q).2.1.length (r q).2.2 := by fun_prop
  have hm := mux (b := fun q : ℕ × (ℕ × St) => q.1) (n := fun q => (u q).2.1.length)
    (v := fun q => (t q).2.2) (v' := fun q => (u q).2.2) (by fun_prop) (fst hd) (by fun_prop) (snd hd)
    (by fun_prop) (by fun_prop)
  exact pair (fst hm) (pair (by fun_prop) (snd hm))

/-- One unrolled iteration. -/
theorem sym_loop {f : (ℕ × (ℕ × St)) × St → St}
    (hf : ∀ {s : (ℕ × (ℕ × St)) × St → St}, PolyTime s → PolyTime fun q => f (q.1, s q)) :
    PolyTime fun q : (ℕ × (ℕ × St)) × St => loopStep q.1.1 (fun s => f (q.1, s)) q.2 := by
  have hr : PolyTime fun q : (ℕ × (ℕ × St)) × St =>
      Staleness.pick q.1.1 q.2.1 q.2.2.2 (q.2.2.1.map Prod.fst) := by fun_prop
  have hc := nonnil (b := fun q : (ℕ × (ℕ × St)) × St => q.1.1) (n := fun q => q.2.2.1.length)
    (by fun_prop) (fst hr) (by fun_prop) (snd hr)
  have ht := hf (pair (fst hc) (snd snd'))
  have hm := mux (b := fun q : (ℕ × (ℕ × St)) × St => q.1.1) (v' := fun q => q.2.2.2) (by fun_prop)
    (fst ht) (length (fst (snd ht))) (snd hc) (snd (snd ht)) (by fun_prop)
  exact pair (fst hm) (pair (fst (snd ht)) (snd hm))

/-- The symbolic execution of a fixed program is polynomial in the number of iterations and the size
of the state. -/
theorem sym (p : Prog) : ∀ {b N : α → ℕ} {s : α → St}, PolyTime b → PolyTime N → PolyTime s →
    PolyTime fun a => sym (b a) (N a) p (s a) := by
  suffices h : PolyTime fun q : ℕ × (ℕ × St) => Staleness.sym q.1 q.2.1 p q.2.2 by
    intro b N s hb hN hs
    exact h.comp (f := fun a => (b a, (N a, s a))) (by fun_prop)
  have use : ∀ {p : Prog}, (PolyTime fun q : ℕ × (ℕ × St) => Staleness.sym q.1 q.2.1 p q.2.2) →
      ∀ {β : Type} [Enc β] {b N : β → ℕ} {s : β → St}, PolyTime b → PolyTime N → PolyTime s →
      PolyTime fun a => Staleness.sym (b a) (N a) p (s a) := by
    intro p h β _ b N s hb hN hs
    exact h.comp (f := fun a => (b a, (N a, s a))) (by fun_prop)
  induction p with
  | id => simp only [Staleness.sym]; fun_prop
  | nil => simp only [Staleness.sym]; fun_prop
  | hd => simp only [Staleness.sym]; fun_prop
  | tl => simp only [Staleness.sym]; fun_prop
  | cons p q hp hq =>
    exact sym_cons hp (t := fun q' => Staleness.sym q'.1 q'.2.1 q
        ((Staleness.sym q'.1 q'.2.1 p q'.2.2).1, ((Staleness.sym q'.1 q'.2.1 p q'.2.2).2.1, q'.2.2.2.2)))
      (use hq (by fun_prop) (by fun_prop) (sym_arg hp))
  | comp p q hp hq =>
    simp only [Staleness.sym]
    exact use hp (by fun_prop) (by fun_prop) hq
  | ite c p q hc hp hq =>
    exact sym_ite hc
      (t := fun q => Staleness.sym q.1 q.2.1 p ((Staleness.sym q.1 q.2.1 c q.2.2).1,
        ((Staleness.sym q.1 q.2.1 c q.2.2).2.1, q.2.2.2.2)))
      (use hp (by fun_prop) (by fun_prop) (sym_arg hc))
      (use hq (by fun_prop) (by fun_prop) (sym_arg (use hp (by fun_prop) (by fun_prop) (sym_arg hc))))
  | loop p hp =>
    have hb : PolySize fun q : ℕ × (ℕ × St) => q.1 := PolySize.size.mono fun q => by
      obtain ⟨b, n, s⟩ := q; simp only [sz_prod, sz_nat]; omega
    have hN : PolySize fun q : ℕ × (ℕ × St) => q.2.1 := PolySize.size.mono fun q => by
      obtain ⟨b, n, s⟩ := q; simp only [sz_prod, sz_nat]; omega
    have hs : PolySize fun q : ℕ × (ℕ × St) => sz q.2.2 := PolySize.size.mono fun q => by
      obtain ⟨b, n, s⟩ := q; simp only [sz_prod]; omega
    have hZ := hs.add (hN.mul (cH_size p hN))
    have hS := stSize_size (((hb.add hs).add (PolySize.const 2)).add
      (hN.mul (stepW_size hZ (cW_size p hN hZ)))) hZ
    refine iterate (f := fun q : ℕ × (ℕ × St) => q.2.1) (g := fun q => q.2.2)
      (h := fun q s => loopStep q.1 (Staleness.sym q.1 q.2.1 p) s) (by fun_prop) (by fun_prop) ?_ hS ?_
    · exact sym_loop (f := fun q => Staleness.sym q.1.1 q.1.2.1 p q.2)
        fun hs => use hp (b := fun q : (ℕ × (ℕ × St)) × St => q.1.1) (N := fun q => q.1.2.1)
          (by fun_prop) (by fun_prop) hs
    · rintro ⟨b, n, s⟩ j hj
      have h1 := loop_bd (w := cW n p (sz s + n * cH n p)) (c := cH n p) (f := Staleness.sym b n p) n
        (bd_self b s) (fun hY h => (sym_bd b n p h).mono (Nat.add_le_add_left (cW_mono n p hY) _) le_rfl)
        j hj
      exact (h1.mono (Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _)
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _)).sz

end PolyTime

end Staleness
