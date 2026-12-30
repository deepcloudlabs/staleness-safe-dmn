import Staleness.Counting

/-!
# Hit policy Unique: pair sets of tables and graphs in polynomial time

`pairsU` computes `{(t(u), t(v)) | (u_k, v_k) ∈ P_k}` for a table with hit policy Unique.  Applied to one
table it yields Theorem 3, applied along a graph it yields Theorem 5 (c).
-/

namespace Staleness

/-- A list as a point. -/
def pt (l : List ℕ) : ℕ → ℕ := fun k => l.getD k 0

/-- The pairs of input `k`. -/
def rel (P : List (List (ℕ × ℕ))) (k : ℕ) : List (ℕ × ℕ) := P.getD k []

/-- The values that are related to values in rule `r`, for every input. -/
def imgB (n : ℕ) (r : Rule) (P : List (List (ℕ × ℕ))) : List (List ℕ) :=
  (List.range n).map fun k => nub (((rel P k).filter fun p => decide (p.1 ∈ side r.1 k)).map Prod.snd)

/-- The same in the other direction. -/
def preB (n : ℕ) (r : Rule) (P : List (List (ℕ × ℕ))) : List (List ℕ) :=
  (List.range n).map fun k => nub (((rel P k).filter fun p => decide (p.2 ∈ side r.1 k)).map Prod.fst)

/-- All values that occur. -/
def occB (n : ℕ) (P : List (List (ℕ × ℕ))) : List (List ℕ) :=
  (List.range n).map fun k => nub ((rel P k).map Prod.fst)

/-- Two rules are matched by related points. -/
def meet (n : ℕ) (r s : Rule) (P : List (List (ℕ × ℕ))) : Bool :=
  (List.range n).all fun k => (rel P k).any fun p => decide (p.1 ∈ side r.1 k) && decide (p.2 ∈ side s.1 k)

/-- The pair set of a table with hit policy Unique. -/
def pairsU (T : Table) (n : ℕ) (P : List (List (ℕ × ℕ))) : List (ℕ × ℕ) :=
  (T.1.flatMap fun r => T.1.flatMap fun s => bif meet n r s P then [(r.2, s.2)] else []) ++
  ((T.1.flatMap fun r => bif gapB T.1 n (imgB n r P) then [(r.2, T.2.1)] else []) ++
  ((T.1.flatMap fun r => bif gapB T.1 n (preB n r P) then [(T.2.1, r.2)] else []) ++
  (bif gapB T.1 n (occB n P) then [(T.2.1, T.2.1)] else [])))

theorem side_map_range {n k : ℕ} (f : ℕ → List ℕ) :
    side ((List.range n).map f) k = if k < n then f k else [] := by
  by_cases h : k < n <;> simp [side, List.getD_eq_getElem?_getD, h]

theorem nodup_side_map {n : ℕ} (f : ℕ → List ℕ) (h : ∀ k, (f k).Nodup) (k : ℕ) :
    (side ((List.range n).map f) k).Nodup := by
  rw [side_map_range]; split_ifs
  · exact h k
  · exact List.nodup_nil

/-- Choose a function on the inputs `0, …, n - 1`. -/
theorem choose_lt {n : ℕ} {p : ℕ → ℕ → Prop} (h : ∀ k < n, ∃ a, p k a) : ∃ f : ℕ → ℕ, ∀ k < n, p k (f k) := by
  classical
  exact ⟨fun k => if hk : k < n then (h k hk).choose else 0, fun k hk => by
    simp only [dite_eq_left hk]; exact (h k hk).choose_spec⟩

/-- `pairsU` computes the pair set, provided that with `(a, b)` the relation contains `(a, a)`. -/
theorem mem_pairsU {T : Table} {n : ℕ} {P : List (List (ℕ × ℕ))} (hv : Valid .unique T n)
    (hP : ∀ k < n, ∀ p ∈ rel P k, (p.1, p.1) ∈ rel P k) (z : ℕ × ℕ) :
    z ∈ pairsU T n P ↔ ∃ u v : ℕ → ℕ, (∀ k < n, (u k, v k) ∈ rel P k) ∧
      z = (outcome .unique T n u, outcome .unique T n v) := by
  have hmeet : ∀ r s : Rule, meet n r s P = true ↔ ∃ u v : ℕ → ℕ, (∀ k < n, (u k, v k) ∈ rel P k) ∧
      matches' n r u = true ∧ matches' n s v = true := by
    intro r s
    simp only [meet, List.all_eq_true, List.mem_range, List.any_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, matches_iff]
    constructor
    · intro h
      have : ∀ k < n, ∃ a, ∃ b, (a, b) ∈ rel P k ∧ a ∈ side r.1 k ∧ b ∈ side s.1 k :=
        fun k hk => by obtain ⟨⟨a, b⟩, h1, h2⟩ := h k hk; exact ⟨a, b, h1, h2⟩
      obtain ⟨u, hu⟩ := choose_lt this
      obtain ⟨v, hv⟩ := choose_lt hu
      exact ⟨u, v, fun k hk => (hv k hk).1, fun k hk => (hv k hk).2.1, fun k hk => (hv k hk).2.2⟩
    · rintro ⟨u, v, h1, h2, h3⟩ k hk
      exact ⟨(u k, v k), h1 k hk, h2 k hk, h3 k hk⟩
  have himg : ∀ r : Rule, gapB T.1 n (imgB n r P) = true ↔ ∃ u v : ℕ → ℕ,
      (∀ k < n, (u k, v k) ∈ rel P k) ∧ matches' n r u = true ∧
      ∀ s ∈ T.1, matches' n s v = false := by
    intro r
    have hnd : ∀ k, (side (imgB n r P) k).Nodup := nodup_side_map _ fun _ => nodup_nub _
    rw [gapB_iff hnd hv]
    constructor
    · rintro ⟨v, h1, h2⟩
      have : ∀ k < n, ∃ a, (a, v k) ∈ rel P k ∧ a ∈ side r.1 k := by
        intro k hk
        have := h1 k hk
        rw [imgB, side_map_range, ite_eq_left hk, mem_nub] at this
        simpa using this
      obtain ⟨u, hu⟩ := choose_lt this
      exact ⟨u, v, fun k hk => (hu k hk).1, matches_iff.2 fun k hk => (hu k hk).2, h2⟩
    · rintro ⟨u, v, h1, h2, h3⟩
      refine ⟨v, fun k hk => ?_, h3⟩
      rw [imgB, side_map_range, ite_eq_left hk, mem_nub]
      simpa using ⟨u k, h1 k hk, matches_iff.1 h2 k hk⟩
  have hpre : ∀ r : Rule, gapB T.1 n (preB n r P) = true ↔ ∃ u v : ℕ → ℕ,
      (∀ k < n, (u k, v k) ∈ rel P k) ∧ matches' n r v = true ∧
      ∀ s ∈ T.1, matches' n s u = false := by
    intro r
    have hnd : ∀ k, (side (preB n r P) k).Nodup := nodup_side_map _ fun _ => nodup_nub _
    rw [gapB_iff hnd hv]
    constructor
    · rintro ⟨u, h1, h2⟩
      have : ∀ k < n, ∃ a, (u k, a) ∈ rel P k ∧ a ∈ side r.1 k := by
        intro k hk
        have := h1 k hk
        rw [preB, side_map_range, ite_eq_left hk, mem_nub] at this
        simpa using this
      obtain ⟨v, hv'⟩ := choose_lt this
      exact ⟨u, v, fun k hk => (hv' k hk).1, matches_iff.2 fun k hk => (hv' k hk).2, h2⟩
    · rintro ⟨u, v, h1, h2, h3⟩
      refine ⟨u, fun k hk => ?_, h3⟩
      rw [preB, side_map_range, ite_eq_left hk, mem_nub]
      simpa using ⟨v k, h1 k hk, matches_iff.1 h2 k hk⟩
  have hocc : gapB T.1 n (occB n P) = true ↔ ∃ u v : ℕ → ℕ,
      (∀ k < n, (u k, v k) ∈ rel P k) ∧ (∀ s ∈ T.1, matches' n s u = false) ∧
      ∀ s ∈ T.1, matches' n s v = false := by
    have hnd : ∀ k, (side (occB n P) k).Nodup := nodup_side_map _ fun _ => nodup_nub _
    rw [gapB_iff hnd hv]
    constructor
    · rintro ⟨u, h1, h2⟩
      refine ⟨u, u, fun k hk => ?_, h2, h2⟩
      have := h1 k hk
      rw [occB, side_map_range, ite_eq_left hk, mem_nub] at this
      obtain ⟨p, hp, e⟩ := List.mem_map.1 this
      exact e ▸ hP k hk p hp
    · rintro ⟨u, v, h1, h2, _⟩
      refine ⟨u, fun k hk => ?_, h2⟩
      rw [occB, side_map_range, ite_eq_left hk, mem_nub]
      exact List.mem_map.2 ⟨_, h1 k hk, rfl⟩
  have hcase : ∀ u, (∃ r ∈ T.1, matches' n r u = true) ∨ ∀ s ∈ T.1, matches' n s u = false := by
    intro u
    by_cases h : ∃ r ∈ T.1, matches' n r u = true
    · exact Or.inl h
    · right
      intro s hs
      by_contra hc
      exact h ⟨s, hs, by simpa using hc⟩
  have hb : ∀ (c : Bool) (y : ℕ × ℕ), z ∈ (bif c then [y] else []) ↔ c = true ∧ z = y := by
    intro c y; cases c <;> simp
  simp only [pairsU, List.mem_append, List.mem_flatMap, hb]
  constructor
  · rintro (⟨r, hr, s, hs, h, rfl⟩ | ⟨r, hr, h, rfl⟩ | ⟨r, hr, h, rfl⟩ | ⟨h, rfl⟩)
    · obtain ⟨u, v, h1, h2, h3⟩ := (hmeet r s).1 h
      exact ⟨u, v, h1, by rw [outcome_unique hv hr h2, outcome_unique hv hs h3]⟩
    · obtain ⟨u, v, h1, h2, h3⟩ := (himg r).1 h
      exact ⟨u, v, h1, by rw [outcome_unique hv hr h2, outcome_default h3]⟩
    · obtain ⟨u, v, h1, h2, h3⟩ := (hpre r).1 h
      exact ⟨u, v, h1, by rw [outcome_unique hv hr h2, outcome_default h3]⟩
    · obtain ⟨u, v, h1, h2, h3⟩ := hocc.1 h
      exact ⟨u, v, h1, by rw [outcome_default h2, outcome_default h3]⟩
  · rintro ⟨u, v, h1, rfl⟩
    rcases hcase u with ⟨r, hr, hu⟩ | hu <;> rcases hcase v with ⟨s, hs, hv'⟩ | hv'
    · exact Or.inl ⟨r, hr, s, hs, (hmeet r s).2 ⟨u, v, h1, hu, hv'⟩, by
        rw [outcome_unique hv hr hu, outcome_unique hv hs hv']⟩
    · exact Or.inr (Or.inl ⟨r, hr, (himg r).2 ⟨u, v, h1, hu, hv'⟩, by
        rw [outcome_unique hv hr hu, outcome_default hv']⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨s, hs, (hpre s).2 ⟨u, v, h1, hv', hu⟩, by
        rw [outcome_unique hv hs hv', outcome_default hu]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hocc.2 ⟨u, v, h1, hu, hv'⟩, by
        rw [outcome_default hu, outcome_default hv']⟩))

/-- The size of the pair set is bounded in terms of the table alone. -/
theorem sz_pairsU (T : Table) (n : ℕ) (P : List (List (ℕ × ℕ))) :
    sz (pairsU T n P) ≤ (sz T * sz T + 2 * sz T + 1) * (2 * sz T + 2) + 1 := by
  have hr : ∀ r ∈ T.1, sz r.2 ≤ sz T := by
    intro r hr
    have h1 := sz_le_of_mem hr
    obtain ⟨a, b⟩ := r
    obtain ⟨c, d⟩ := T
    simp only [sz_prod] at *; omega
  have hd : sz T.2.1 ≤ sz T := by
    obtain ⟨c, d, e⟩ := T
    simp only [sz_prod]; omega
  have hl : T.1.length ≤ sz T := by
    have := length_lt_sz T.1
    obtain ⟨c, d⟩ := T
    simp only [sz_prod] at *; omega
  have hf : ∀ (l : List Rule) (g : Rule → List (ℕ × ℕ)) (m : ℕ), (∀ r, (g r).length ≤ m) →
      (l.flatMap g).length ≤ l.length * m := by
    intro l g m h
    induction l with
    | nil => simp
    | cons r l ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have := h r; nlinarith
  have hc : ∀ (c : Bool) (y : ℕ × ℕ), (bif c then [y] else []).length ≤ 1 := by
    intro c y; cases c <;> simp
  have hlen : (pairsU T n P).length ≤ sz T * sz T + 2 * sz T + 1 := by
    simp only [pairsU, List.length_append]
    have h1 := hf T.1 (fun r => T.1.flatMap fun s => bif meet n r s P then [(r.2, s.2)] else [])
      (T.1.length * 1) fun r => hf T.1 _ 1 fun s => hc _ _
    have h2 := hf T.1 (fun r => bif gapB T.1 n (imgB n r P) then [(r.2, T.2.1)] else []) 1
      fun r => hc _ _
    have h3 := hf T.1 (fun r => bif gapB T.1 n (preB n r P) then [(T.2.1, r.2)] else []) 1
      fun r => hc _ _
    have h4 := hc (gapB T.1 n (occB n P)) (T.2.1, T.2.1)
    have h5 : T.1.length * (T.1.length * 1) ≤ sz T * sz T := by
      rw [Nat.mul_one]; exact Nat.mul_le_mul hl hl
    omega
  refine (sz_list_le _ (2 * sz T + 1) ?_).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hlen) 1)
  have hb : ∀ (z : ℕ × ℕ) (c : Bool) (y : ℕ × ℕ), z ∈ (bif c then [y] else []) → z = y := by
    intro z c y; cases c <;> simp
  intro z hz
  simp only [pairsU, List.mem_append, List.mem_flatMap] at hz
  rcases hz with ⟨r, h1, s, h2, h⟩ | ⟨r, h1, h⟩ | ⟨r, h1, h⟩ | h
  all_goals
    obtain rfl := hb _ _ _ h
    rw [sz_prod]
  · have := hr r h1; have := hr s h2; omega
  · have := hr r h1; omega
  · have := hr r h1; omega
  · omega

namespace PolyTime

variable {α : Type} [Enc α]

@[fun_prop]
theorem rel {f : α → List (List (ℕ × ℕ))} {g : α → ℕ} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun a => rel (f a) (g a) := by
  unfold Staleness.rel; fun_prop

@[fun_prop]
theorem imgB {f : α → ℕ} {g : α → Rule} {h : α → List (List (ℕ × ℕ))} (hf : PolyTime f)
    (hg : PolyTime g) (hh : PolyTime h) : PolyTime fun a => imgB (f a) (g a) (h a) := by
  unfold Staleness.imgB; fun_prop

@[fun_prop]
theorem preB {f : α → ℕ} {g : α → Rule} {h : α → List (List (ℕ × ℕ))} (hf : PolyTime f)
    (hg : PolyTime g) (hh : PolyTime h) : PolyTime fun a => preB (f a) (g a) (h a) := by
  unfold Staleness.preB; fun_prop

@[fun_prop]
theorem occB {f : α → ℕ} {h : α → List (List (ℕ × ℕ))} (hf : PolyTime f) (hh : PolyTime h) :
    PolyTime fun a => occB (f a) (h a) := by
  unfold Staleness.occB; fun_prop

@[fun_prop]
theorem meet {f : α → ℕ} {g g' : α → Rule} {h : α → List (List (ℕ × ℕ))} (hf : PolyTime f)
    (hg : PolyTime g) (hg' : PolyTime g') (hh : PolyTime h) :
    PolyTime fun a => meet (f a) (g a) (g' a) (h a) := by
  unfold Staleness.meet; fun_prop

@[fun_prop]
theorem pairsU {f : α → Table} {g : α → ℕ} {h : α → List (List (ℕ × ℕ))} (hf : PolyTime f)
    (hg : PolyTime g) (hh : PolyTime h) : PolyTime fun a => pairsU (f a) (g a) (h a) := by
  unfold Staleness.pairsU; fun_prop

end PolyTime

/-! ### Theorem 3 -/

/-- The pairs of the free inputs of a box when input `i` is tested. -/
def freeB (B : List (List ℕ)) (i k : ℕ) : List (ℕ × ℕ) :=
  bif decide (k = i) then (side B k).flatMap fun a => (side B k).map fun b => (a, b)
  else (side B k).map fun a => (a, a)

theorem mem_freeB {B : List (List ℕ)} {i k : ℕ} {z : ℕ × ℕ} :
    z ∈ freeB B i k ↔ z.1 ∈ side B k ∧ z.2 ∈ side B k ∧ (k ≠ i → z.1 = z.2) := by
  obtain ⟨a, b⟩ := z
  by_cases h : k = i
  · simp [freeB, h]
  · simp only [freeB, h, decide_false, Bool.cond_false, List.mem_map, Prod.mk.injEq]
    constructor
    · rintro ⟨c, hc, rfl, rfl⟩; exact ⟨hc, hc, fun _ => rfl⟩
    · rintro ⟨h1, _, h3⟩; exact ⟨a, h1, rfl, h3 h⟩

/-- The algorithm for `Ess(B)` of a table with hit policy Unique. -/
def essU (I : Inst) : List ℕ :=
  (List.range I.2.length).filter fun i =>
    (pairsU I.1 I.2.length ((List.range I.2.length).map (freeB I.2 i))).any fun z => !decide (z.1 = z.2)

theorem rel_map_range {n k : ℕ} (hk : k < n) (f : ℕ → List (ℕ × ℕ)) :
    rel ((List.range n).map f) k = f k := by simp [rel, List.getD_eq_getElem?_getD, hk]

theorem mem_essU {I : Inst} (hv : Valid .unique I.1 I.2.length) (i : Fin I.2.length) :
    (i : ℕ) ∈ essU I ↔ i ∈ EssInst .unique I := by
  have hP : ∀ k < I.2.length, ∀ p ∈ rel ((List.range I.2.length).map (freeB I.2 i)) k,
      (p.1, p.1) ∈ rel ((List.range I.2.length).map (freeB I.2 i)) k := by
    intro k hk p hp
    rw [rel_map_range hk, mem_freeB] at *
    exact ⟨hp.1, hp.1, fun _ => rfl⟩
  simp only [essU, List.mem_filter, List.mem_range, i.2, true_and, List.any_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, mem_pairsU hv hP]
  constructor
  · rintro ⟨z, ⟨u, v, h, rfl⟩, hne⟩
    have h' : ∀ k < I.2.length, u k ∈ side I.2 k ∧ v k ∈ side I.2 k ∧ (k ≠ i → u k = v k) :=
      fun k hk => by have := h k hk; rwa [rel_map_range hk, mem_freeB] at this
    refine ⟨fun k => u k, fun k => (h' k k.2).1, fun k => v k, fun k => (h' k k.2).2.1,
      fun k hk => (h' k k.2).2.2 fun e => hk (Fin.ext e), ?_⟩
    simp only [tableFn]
    rwa [outcome_congr (y := u) fun k hk => ext_lt (fun k : Fin I.2.length => u k) hk,
      outcome_congr (y := v) fun k hk => ext_lt (fun k : Fin I.2.length => v k) hk]
  · rintro ⟨p, hp, q, hq, hpq, hne⟩
    refine ⟨_, ⟨ext p, ext q, fun k hk => ?_, rfl⟩, hne⟩
    rw [rel_map_range hk, mem_freeB, ext_lt _ hk, ext_lt _ hk]
    exact ⟨hp ⟨k, hk⟩, hq ⟨k, hk⟩, fun h => hpq ⟨k, hk⟩ fun e => h (congrArg Fin.val e)⟩

@[fun_prop]
theorem PolyTime.freeB {α : Type} [Enc α] {f : α → List (List ℕ)} {g h : α → ℕ} (hf : PolyTime f)
    (hg : PolyTime g) (hh : PolyTime h) : PolyTime fun a => freeB (f a) (g a) (h a) := by
  unfold Staleness.freeB; fun_prop

theorem essU_poly : PolyTime essU := by unfold essU; fun_prop

/-- **Theorem 3.** For tables with hit policy Unique, `Ess(B)` can be computed in polynomial time. -/
theorem unique_ess_polyTime : ∃ e : Inst → List ℕ, PolyTime e ∧
    ∀ I, Valid .unique I.1 I.2.length → ∀ i : Fin I.2.length, (i : ℕ) ∈ e I ↔ i ∈ EssInst .unique I :=
  ⟨essU, essU_poly, fun _ hv i => mem_essU hv i⟩

/-- **Theorem 3.** For tables with hit policy Unique, safety of a box can be decided in polynomial
time. -/
theorem unique_safe_polyTime : ∃ s : Inst → Bool, PolyTime s ∧
    ∀ I, Valid .unique I.1 I.2.length → (s I = true ↔ SafeInst .unique I) := by
  refine ⟨fun I => (essU I).isEmpty, essU_poly.isEmpty, fun I hv => ?_⟩
  rw [SafeInst, safe_iff_ess_empty, List.isEmpty_iff, List.eq_nil_iff_forall_not_mem,
    Set.eq_empty_iff_forall_notMem]
  constructor
  · intro h i hi; exact h i ((mem_essU hv i).2 hi)
  · intro h i hi
    have hi' : i < I.2.length := by
      have := (List.mem_filter.1 hi).1; simpa using this
    exact h ⟨i, hi'⟩ ((mem_essU hv ⟨i, hi'⟩).1 hi)

end Staleness
