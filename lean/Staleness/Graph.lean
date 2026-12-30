import Staleness.Basic

/-!
# Decision requirements graphs and pair propagation (Section 5, Theorem 5 (a) and (b))

A graph is a list of nodes in topological order, and the last node is the top decision.  A node has a
function (the table) and a list of sources.  A source is a free input `inl i` or the result of an
earlier node `inr j`.  `V` contains the values of all free inputs and all outcomes.  A source `inr j`
that does not refer to an earlier node reads the fixed value `d` (`null`), so that no side condition is
needed.
-/

namespace Staleness.Graph

open Set

variable {ι V : Type*}

/-- A table in a graph: its function and where its inputs come from. -/
structure Node (ι V : Type*) where
  fn : List V → V
  src : List (ι ⊕ ℕ)

/-- The value of a source, given the free inputs and the results so far. -/
def look (d : V) (x : ι → V) (vs : List V) : ι ⊕ ℕ → V
  | .inl i => x i
  | .inr j => vs.getD j d

/-- The results of all nodes for the free inputs `x`. -/
def vals (d : V) (ns : List (Node ι V)) (x : ι → V) : List V :=
  ns.foldl (fun vs nd => vs ++ [nd.fn (nd.src.map (look d x vs))]) []

/-- The outcome of the top decision, as a function of the free inputs. -/
def top (d : V) (ns : List (Node ι V)) (x : ι → V) : V := (vals d ns x).getLastD d

/-- The pairs of a source. -/
def lookP (d : V) (P : ι → Set (V × V)) (ps : List (Set (V × V))) : ι ⊕ ℕ → Set (V × V)
  | .inl i => P i
  | .inr j => ps.getD j {(d, d)}

/-- `P_t = {(t(u), t(v)) | (u_k, v_k) ∈ P_{y_k} for all k}`.  The list `w` contains the pairs
`(u_k, v_k)`. -/
def step (nd : Node ι V) (L : ι ⊕ ℕ → Set (V × V)) : Set (V × V) :=
  {z | ∃ w : List (V × V), List.Forall₂ (fun p s => p ∈ L s) w nd.src ∧
    z = (nd.fn (w.map Prod.fst), nd.fn (w.map Prod.snd))}

/-- The pair sets of all nodes. -/
def pairs (d : V) (ns : List (Node ι V)) (P : ι → Set (V × V)) : List (Set (V × V)) :=
  ns.foldl (fun ps nd => ps ++ [step nd (lookP d P ps)]) []

/-- The pair sets of the free inputs when input `i` is tested in the box `B`. -/
def freePairs (B : ι → Set V) (i k : ι) : Set (V × V) :=
  {z | z.1 ∈ B k ∧ z.2 ∈ B k ∧ (k ≠ i → z.1 = z.2)}

/-- The set of free inputs for which the top decision obtains a pair of different outcomes. -/
def hatEss (d : V) (ns : List (Node ι V)) (B : ι → Set V) : Set ι :=
  {i | ∃ z ∈ (pairs d ns (freePairs B i)).getLastD {(d, d)}, z.1 ≠ z.2}

/-- Each free input and each intermediate outcome is used in at most one place. -/
def UsedOnce (ns : List (Node ι V)) : Prop := (ns.flatMap Node.src).Nodup

theorem freePairs_self (B : ι → Set V) (i : ι) : freePairs B i i = B i ×ˢ B i := by
  ext z; simp [freePairs]

theorem freePairs_ne (B : ι → Set V) {i k : ι} (h : k ≠ i) :
    freePairs B i k = {z | ∃ a ∈ B k, z = (a, a)} := by
  ext ⟨a, b⟩
  simp only [freePairs, mem_ofPred_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, _, h3⟩; exact ⟨a, h1, rfl, (h3 h).symm⟩
  · rintro ⟨c, hc, rfl, rfl⟩; exact ⟨hc, hc, fun _ => rfl⟩

theorem vals_concat (d : V) (ns : List (Node ι V)) (nd : Node ι V) (x : ι → V) :
    vals d (ns ++ [nd]) x = vals d ns x ++ [nd.fn (nd.src.map (look d x (vals d ns x)))] := by
  simp [vals]

theorem pairs_concat (d : V) (ns : List (Node ι V)) (nd : Node ι V) (P : ι → Set (V × V)) :
    pairs d (ns ++ [nd]) P = pairs d ns P ++ [step nd (lookP d P (pairs d ns P))] := by
  simp [pairs]

theorem vals_length (d : V) (ns : List (Node ι V)) (x : ι → V) : (vals d ns x).length = ns.length := by
  induction ns using List.reverseRecOn with
  | nil => rfl
  | append_singleton ns nd ih => simp [vals_concat, ih]

theorem pairs_length (d : V) (ns : List (Node ι V)) (P : ι → Set (V × V)) :
    (pairs d ns P).length = ns.length := by
  induction ns using List.reverseRecOn with
  | nil => rfl
  | append_singleton ns nd ih => simp [pairs_concat, ih]

theorem getD_concat {α : Type*} (l : List α) (a d : α) (j : ℕ) :
    (l ++ [a]).getD j d = if j = l.length then a else l.getD j d := by
  rcases lt_trichotomy j l.length with h | h | h
  · rw [ite_eq_right h.ne, List.getD_append _ _ _ _ h]
  · subst h; simp
  · rw [ite_eq_right h.ne', List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ h.le]

theorem getLastD_eq_getD {α : Type*} (l : List α) (d : α) : l.getLastD d = l.getD (l.length - 1) d := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a _ => simp

/-! ### Part (a) -/

theorem pair_mem (d : V) (ns : List (Node ι V)) (B : ι → Set V) (i : ι) {p q : ι → V}
    (hp : p ∈ box B) (hq : q ∈ box B) (hpq : ∀ k, k ≠ i → p k = q k) (j : ℕ) :
    ((vals d ns p).getD j d, (vals d ns q).getD j d) ∈
      (pairs d ns (freePairs B i)).getD j {(d, d)} := by
  induction ns using List.reverseRecOn generalizing j with
  | nil => simp [vals, pairs]
  | append_singleton ns nd ih =>
    rw [vals_concat, vals_concat, pairs_concat, getD_concat, getD_concat, getD_concat, vals_length,
      vals_length, pairs_length]
    by_cases hj : j = ns.length
    · rw [ite_eq_left hj, ite_eq_left hj, ite_eq_left hj]
      refine ⟨nd.src.map fun s => (look d p (vals d ns p) s, look d q (vals d ns q) s), ?_, ?_⟩
      · rw [List.forall₂_map_left_iff, List.forall₂_same]
        rintro (k | k) _
        · exact ⟨hp k, hq k, hpq k⟩
        · exact ih k
      · simp [List.map_map, Function.comp_def]
    · rw [ite_eq_right hj, ite_eq_right hj, ite_eq_right hj]
      exact ih j

/-- **Theorem 5 (a), first part.** Pair propagation misses no essential input. -/
theorem ess_subset_hatEss (d : V) (ns : List (Node ι V)) (B : ι → Set V) :
    Ess (D := fun _ => V) (top d ns) B ⊆ hatEss d ns B := by
  rintro i ⟨p, hp, q, hq, hpq, hne⟩
  refine ⟨(top d ns p, top d ns q), ?_, hne⟩
  have := pair_mem d ns B i hp hq hpq (ns.length - 1)
  rwa [top, top, getLastD_eq_getD, getLastD_eq_getD, getLastD_eq_getD, vals_length, vals_length,
    pairs_length]

/-- **Theorem 5 (a), second part.** The propagated set is sufficient. -/
theorem hatEss_sufficient [Finite ι] (d : V) (ns : List (Node ι V)) (B : ι → Set V) :
    Sufficient (D := fun _ => V) (top d ns) B (hatEss d ns B) :=
  (sufficient_iff (D := fun _ => V) _ _ _).2 (ess_subset_hatEss d ns B)

/-- **Theorem 5 (a), third part.** If the propagated set is empty, the box is safe. -/
theorem safe_of_hatEss_empty [Finite ι] (d : V) (ns : List (Node ι V)) (B : ι → Set V)
    (h : hatEss d ns B = ∅) : Safe (D := fun _ => V) (top d ns) B :=
  (safe_iff_ess_empty (D := fun _ => V) _ _).2
    (subset_empty_iff.1 (h ▸ ess_subset_hatEss d ns B))

/-! ### Part (b) -/

/-- The free inputs on which a source depends. -/
def lookS (ss : List (Set ι)) : ι ⊕ ℕ → Set ι
  | .inl i => {i}
  | .inr j => ss.getD j ∅

/-- The free inputs on which each node depends. -/
def supp (ns : List (Node ι V)) : List (Set ι) :=
  ns.foldl (fun ss nd => ss ++ [{i | ∃ s ∈ nd.src, i ∈ lookS ss s}]) []

theorem supp_concat (ns : List (Node ι V)) (nd : Node ι V) :
    supp (ns ++ [nd]) = supp ns ++ [{i | ∃ s ∈ nd.src, i ∈ lookS (supp ns) s}] := by
  simp [supp]

theorem supp_length (ns : List (Node ι V)) : (supp ns).length = ns.length := by
  induction ns using List.reverseRecOn with
  | nil => rfl
  | append_singleton ns nd ih => simp [supp_concat, ih]

theorem vals_congr (d : V) (ns : List (Node ι V)) {x y : ι → V} (j : ℕ)
    (h : ∀ i ∈ (supp ns).getD j ∅, x i = y i) : (vals d ns x).getD j d = (vals d ns y).getD j d := by
  induction ns using List.reverseRecOn generalizing j with
  | nil => simp [vals]
  | append_singleton ns nd ih =>
    rw [supp_concat, getD_concat, supp_length] at h
    rw [vals_concat, vals_concat, getD_concat, getD_concat, vals_length, vals_length]
    by_cases hj : j = ns.length
    · rw [ite_eq_left hj] at h
      rw [ite_eq_left hj, ite_eq_left hj]
      congr 1
      refine List.map_congr_left ?_
      rintro (k | k) hs
      · exact h k ⟨_, hs, rfl⟩
      · exact ih k fun i hi => h i ⟨_, hs, hi⟩
    · rw [ite_eq_right hj] at h
      rw [ite_eq_right hj, ite_eq_right hj]
      exact ih j h

theorem look_congr (d : V) (ns : List (Node ι V)) {x y : ι → V} (s : ι ⊕ ℕ)
    (h : ∀ i ∈ lookS (supp ns) s, x i = y i) :
    look d x (vals d ns x) s = look d y (vals d ns y) s := by
  cases s with
  | inl k => exact h k rfl
  | inr k => exact vals_congr d ns k h

theorem used_concat (ns : List (Node ι V)) (nd : Node ι V) :
    (ns ++ [nd]).flatMap Node.src = ns.flatMap Node.src ++ nd.src := by simp

/-- A node depends only on free inputs that are used somewhere. -/
theorem supp_used (ns : List (Node ι V)) (j : ℕ) (i : ι) (h : i ∈ (supp ns).getD j ∅) :
    Sum.inl i ∈ ns.flatMap Node.src := by
  induction ns using List.reverseRecOn generalizing j with
  | nil => simp [supp] at h
  | append_singleton ns nd ih =>
    rw [used_concat, List.mem_append]
    rw [supp_concat, getD_concat, supp_length] at h
    by_cases hj : j = ns.length
    · rw [ite_eq_left hj] at h
      obtain ⟨s | s, hs, hi⟩ := h
      · obtain rfl : i = s := hi
        exact Or.inr hs
      · exact Or.inl (ih s hi)
    · rw [ite_eq_right hj] at h
      exact Or.inl (ih j h)

/-- Different sources that have not been used yet depend on different free inputs. -/
theorem lookS_disjoint (ns : List (Node ι V)) (h : UsedOnce ns) (s t : ι ⊕ ℕ) (hst : s ≠ t)
    (hs : s ∉ ns.flatMap Node.src) (ht : t ∉ ns.flatMap Node.src) (i : ι)
    (his : i ∈ lookS (supp ns) s) (hit : i ∈ lookS (supp ns) t) : False := by
  induction ns using List.reverseRecOn generalizing s t i with
  | nil =>
    rcases s with s | s <;> rcases t with t | t <;> simp [lookS, supp] at his hit
    exact hst (by rw [← his, ← hit])
  | append_singleton ns nd ih =>
    have hu : (ns.flatMap Node.src ++ nd.src).Nodup := by
      have := h; rwa [UsedOnce, used_concat] at this
    have hn : UsedOnce ns := hu.of_append_left
    have hdis := List.disjoint_of_nodup_append hu
    rw [used_concat, List.mem_append, not_or] at hs ht
    -- the free inputs of a source in the longer graph
    have key : ∀ r : ι ⊕ ℕ, i ∈ lookS (supp (ns ++ [nd])) r →
        i ∈ lookS (supp ns) r ∨ (r = .inr ns.length ∧ ∃ s ∈ nd.src, i ∈ lookS (supp ns) s) := by
      rintro (r | r) hr
      · exact Or.inl hr
      · simp only [lookS, supp_concat] at hr
        rw [getD_concat, supp_length] at hr
        by_cases hj : r = ns.length
        · rw [ite_eq_left hj] at hr
          exact Or.inr ⟨by rw [hj], hr⟩
        · rw [ite_eq_right hj] at hr
          exact Or.inl hr
    rcases key s his with h1 | ⟨e1, r1, hr1, h1⟩ <;> rcases key t hit with h2 | ⟨e2, r2, hr2, h2⟩
    · exact ih hn s t hst hs.1 ht.1 i h1 h2
    · exact ih hn s r2 (fun e => hs.2 (e ▸ hr2)) hs.1 (fun hm => hdis hm hr2) i h1 h2
    · exact ih hn r1 t (fun e => ht.2 (e ▸ hr1)) (fun hm => hdis hm hr1) ht.1 i h1 h2
    · exact hst (e1.trans e2.symm)

theorem forall₂_choose {α β γ : Type*} [DecidableEq β] (Q : γ → β → Prop) (φ : γ → β → α)
    (w : List α) (src : List β) (hn : src.Nodup)
    (h : List.Forall₂ (fun z s => ∃ g, Q g s ∧ z = φ g s) w src) (hγ : Nonempty γ) :
    ∃ G : β → γ, (∀ s ∈ src, Q (G s) s) ∧ w = src.map fun s => φ (G s) s := by
  induction h with
  | nil => exact ⟨fun _ => hγ.some, by simp, rfl⟩
  | @cons z s w src hz _ ih =>
    obtain ⟨g, hg, rfl⟩ := hz
    obtain ⟨hs, hn⟩ := List.nodup_cons.1 hn
    obtain ⟨G, hG, rfl⟩ := ih hn
    have hne : ∀ r ∈ src, r ≠ s := fun r hr e => hs (e ▸ hr)
    refine ⟨Function.update G s g, ?_, ?_⟩
    · intro r hr
      rcases List.mem_cons.1 hr with rfl | hr
      · simpa using hg
      · simpa [hne r hr] using hG r hr
    · simp only [List.map_cons, Function.update_self]
      congr 1
      exact List.map_congr_left fun r hr => by simp [hne r hr]

theorem pair_realised (d : V) (ns : List (Node ι V)) (hu : UsedOnce ns) (B : ι → Set V)
    (hB : (box (D := fun _ => V) B).Nonempty) (i : ι) (j : ℕ) (z : V × V)
    (hz : z ∈ (pairs d ns (freePairs B i)).getD j {(d, d)}) :
    ∃ g : (ι → V) × (ι → V), (g.1 ∈ box B ∧ g.2 ∈ box B ∧ ∀ k, k ≠ i → g.1 k = g.2 k) ∧
      z = ((vals d ns g.1).getD j d, (vals d ns g.2).getD j d) := by
  classical
  obtain ⟨x₀, hx₀⟩ := hB
  induction ns using List.reverseRecOn generalizing j z with
  | nil =>
    refine ⟨(x₀, x₀), ⟨hx₀, hx₀, fun _ _ => rfl⟩, ?_⟩
    simpa [vals, pairs] using hz
  | append_singleton ns nd ih =>
    have hu' : (ns.flatMap Node.src ++ nd.src).Nodup := by
      have := hu; rwa [UsedOnce, used_concat] at this
    have hn : UsedOnce ns := hu'.of_append_left
    have hdis := List.disjoint_of_nodup_append hu'
    rw [pairs_concat, getD_concat, pairs_length] at hz
    simp only [vals_concat, getD_concat, vals_length]
    by_cases hj : j = ns.length
    · rw [ite_eq_left hj] at hz
      simp only [ite_eq_left hj]
      obtain ⟨w, hw, rfl⟩ := hz
      -- every pair of a source is realised by two points
      have hreal : List.Forall₂ (fun z s => ∃ g : (ι → V) × (ι → V),
          (g.1 ∈ box (D := fun _ => V) B ∧ g.2 ∈ box (D := fun _ => V) B ∧
            ∀ k, k ≠ i → g.1 k = g.2 k) ∧
          z = (look d g.1 (vals d ns g.1) s, look d g.2 (vals d ns g.2) s)) w nd.src := by
        refine hw.imp ?_
        rintro z (k | k) hz
        · obtain ⟨h1, h2, h3⟩ := hz
          refine ⟨(Function.update x₀ k z.1, Function.update x₀ k z.2), ⟨?_, ?_, ?_⟩, ?_⟩
          · intro l
            by_cases hl : l = k
            · subst hl; simpa using h1
            · simpa [hl] using hx₀ l
          · intro l
            by_cases hl : l = k
            · subst hl; simpa using h2
            · simpa [hl] using hx₀ l
          · intro l hl
            by_cases hlk : l = k
            · subst hlk; simpa using h3 hl
            · simp [hlk]
          · simp [look]
        · exact ih hn k z hz
      obtain ⟨G, hG, rfl⟩ := forall₂_choose _ _ w nd.src (hu'.of_append_right) hreal ⟨(x₀, x₀)⟩
      -- combine the points: the sources depend on disjoint sets of free inputs
      let H : ι → (ι → V) × (ι → V) := fun k =>
        if h : ∃ s ∈ nd.src, k ∈ lookS (supp ns) s then G h.choose else (x₀, x₀)
      have hH : ∀ s ∈ nd.src, ∀ k ∈ lookS (supp ns) s, H k = G s := by
        intro s hs k hk
        have h : ∃ s ∈ nd.src, k ∈ lookS (supp ns) s := ⟨s, hs, hk⟩
        have hc := h.choose_spec
        have : h.choose = s := by
          by_contra hne
          exact lookS_disjoint ns hn _ _ hne (fun hm => hdis hm hc.1) (fun hm => hdis hm hs) k hc.2 hk
        simp only [H, dite_eq_left h, this]
      have hHB : ∀ k, (H k).1 k ∈ B k ∧ (H k).2 k ∈ B k ∧ (k ≠ i → (H k).1 k = (H k).2 k) := by
        intro k
        by_cases h : ∃ s ∈ nd.src, k ∈ lookS (supp ns) s
        · obtain ⟨s, hs, hk⟩ := h
          rw [hH s hs k hk]
          obtain ⟨h1, h2, h3⟩ := hG s hs
          exact ⟨h1 k, h2 k, h3 k⟩
        · simp only [H, dite_eq_right h]
          exact ⟨hx₀ k, hx₀ k, fun _ => by first | rfl | trivial⟩
      refine ⟨(fun k => (H k).1 k, fun k => (H k).2 k),
        ⟨fun k => (hHB k).1, fun k => (hHB k).2.1, fun k => (hHB k).2.2⟩, ?_⟩
      simp only [List.map_map, Function.comp_def]
      congr 2
      · refine List.map_congr_left fun s hs => look_congr d ns s fun k hk => ?_
        simp only [hH s hs k hk]
      · refine List.map_congr_left fun s hs => look_congr d ns s fun k hk => ?_
        simp only [hH s hs k hk]
    · rw [ite_eq_right hj] at hz
      simp only [ite_eq_right hj]
      exact ih hn j z hz

/-- **Theorem 5 (b).** If each free input and each intermediate outcome is used in only one place, pair
propagation is exact.  Extra assumption: the box is not empty (it contains the current input). -/
theorem hatEss_eq_ess (d : V) (ns : List (Node ι V)) (hu : UsedOnce ns) (B : ι → Set V)
    (hB : (box (D := fun _ => V) B).Nonempty) :
    hatEss d ns B = Ess (D := fun _ => V) (top d ns) B := by
  refine Subset.antisymm ?_ (ess_subset_hatEss d ns B)
  rintro i ⟨z, hz, hne⟩
  rw [getLastD_eq_getD] at hz
  obtain ⟨⟨p, q⟩, ⟨hp, hq, hpq⟩, rfl⟩ := pair_realised d ns hu B hB i _ z hz
  refine ⟨p, hp, q, hq, hpq, ?_⟩
  rw [pairs_length] at hne
  rwa [top, top, getLastD_eq_getD, getLastD_eq_getD, vals_length, vals_length]

/-- Why the extra assumption is needed: with an empty side, an unrelated input can be reported although
no input is essential. -/
theorem empty_box_counterexample :
    ∃ (ns : List (Node (Fin 2) ℕ)) (B : Fin 2 → Set ℕ), UsedOnce ns ∧
      hatEss 0 ns B ≠ Ess (D := fun _ => ℕ) (top 0 ns) B := by
  refine ⟨[⟨fun l => l.headD 0, [.inl 0]⟩], fun k => if k = 0 then {0, 1} else ∅, ?_, ?_⟩
  · simp [UsedOnce]
  · intro h
    have h0 : (0 : Fin 2) ∈ hatEss 0 [⟨fun l => l.headD 0, [.inl 0]⟩]
        (fun k : Fin 2 => if k = 0 then ({0, 1} : Set ℕ) else ∅) := by
      refine ⟨(0, 1), ?_, by simp⟩
      refine ⟨[(0, 1)], ?_, by simp⟩
      simp [lookP, freePairs]
    rw [h] at h0
    obtain ⟨p, hp, _⟩ := h0
    simpa using hp 1

end Staleness.Graph
