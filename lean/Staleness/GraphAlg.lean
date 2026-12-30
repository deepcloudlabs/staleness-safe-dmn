import Staleness.Graph
import Staleness.Hardness

/-!
# Decision requirements graphs of tables with hit policy Unique (Theorem 5 (c) and (d))
-/

namespace Staleness

open Polynomial

/-- A table in a graph, with a source for each of its inputs: a free input `inl k` or the result of the
node with number `j`, `inr j`. -/
abbrev GNode := Table × List (ℕ ⊕ ℕ)

/-- An instance: the nodes in topological order, the last one being the top decision, and a box for the
free inputs. -/
abbrev GInst := List GNode × List (List ℕ)

/-- A source as a source of an abstract graph with `n` free inputs.  Numbers of free inputs that do not
exist are mapped to a node `m` that does not exist; legal instances do not contain them. -/
def absSrc (n m : ℕ) : ℕ ⊕ ℕ → Fin n ⊕ ℕ
  | .inl k => if h : k < n then .inl ⟨k, h⟩ else .inr m
  | .inr j => .inr j

/-- A node as a node of an abstract graph.  The function is the one of the table under Unique. -/
def absNode (n m : ℕ) (nd : GNode) : Graph.Node (Fin n) ℕ :=
  ⟨fun l => outcome .unique nd.1 l.length (pt l), nd.2.map (absSrc n m)⟩

/-- The abstract graph of an instance. -/
def absGraph (I : GInst) : List (Graph.Node (Fin I.2.length) ℕ) :=
  I.1.map (absNode I.2.length I.1.length)

/-- The outcome of the top decision as a function of the free inputs. -/
def graphFn (I : GInst) : (Fin I.2.length → ℕ) → ℕ := Graph.top 0 (absGraph I)

/-- The source exists for the node with number `j`. -/
def SrcOk (n j : ℕ) (s : ℕ ⊕ ℕ) : Prop := Sum.elim (fun k => k < n) (fun i => i < j) s

/-- A legal graph: each source is an existing free input or an earlier node, and all tables are legal
for hit policy Unique. -/
def GValid (I : GInst) : Prop :=
  (∀ j < I.1.length, ∀ s ∈ (I.1.getD j (([], (0, [])), [])).2, SrcOk I.2.length j s) ∧
  ∀ nd ∈ I.1, Valid .unique nd.1 nd.2.length

/-- The box is safe for the graph. -/
def GSafe (I : GInst) : Prop := Safe (D := fun _ => ℕ) (graphFn I) (boxOf I.2)

/-! ### Theorem 5 (c): the algorithm -/

/-- The pairs of a source. -/
def lookL (B : List (List ℕ)) (i : ℕ) (ps : List (List (ℕ × ℕ))) (s : ℕ ⊕ ℕ) : List (ℕ × ℕ) :=
  Sum.elim (fun k => bif decide (k < B.length) then freeB B i k else [(0, 0)])
    (fun j => ps.getD j [(0, 0)]) s

/-- The pairs of a table. -/
def stepL (B : List (List ℕ)) (i : ℕ) (ps : List (List (ℕ × ℕ))) (nd : GNode) : List (ℕ × ℕ) :=
  pairsU nd.1 nd.2.length (nd.2.map (lookL B i ps))

/-- The pairs of all tables. -/
def pairsL (B : List (List ℕ)) (i : ℕ) (G : List GNode) : List (List (ℕ × ℕ)) :=
  G.foldl (fun ps nd => ps ++ [stepL B i ps nd]) []

/-- The algorithm for the propagated set. -/
def hatU (I : GInst) : List ℕ :=
  (List.range I.2.length).filter fun i =>
    ((pairsL I.2 i I.1).getLastD [(0, 0)]).any fun z => !decide (z.1 = z.2)

theorem pairsL_concat (B : List (List ℕ)) (i : ℕ) (G : List GNode) (nd : GNode) :
    pairsL B i (G ++ [nd]) = pairsL B i G ++ [stepL B i (pairsL B i G) nd] := by
  simp [pairsL]

theorem pairsL_length (B : List (List ℕ)) (i : ℕ) (G : List GNode) :
    (pairsL B i G).length = G.length := by
  induction G using List.reverseRecOn with
  | nil => rfl
  | append_singleton G nd ih => simp [pairsL_concat, ih]

/-- With `(a, b)` a pair list contains `(a, a)`. -/
def Refl (l : List (ℕ × ℕ)) : Prop := ∀ p ∈ l, (p.1, p.1) ∈ l

theorem rel_map {l : List (ℕ ⊕ ℕ)} {f : ℕ ⊕ ℕ → List (ℕ × ℕ)} {k : ℕ} (hk : k < l.length) :
    rel (l.map f) k = f l[k] := by
  simp [rel, List.getD_eq_getElem?_getD, hk]

/-- One table: the algorithm computes the set `P_t`. -/
theorem stepL_spec {n m : ℕ} {nd : GNode} (hv : Valid .unique nd.1 nd.2.length)
    {f : ℕ ⊕ ℕ → List (ℕ × ℕ)} {L : Fin n ⊕ ℕ → Set (ℕ × ℕ)}
    (hf : ∀ s z, z ∈ f s ↔ z ∈ L (absSrc n m s)) (hr : ∀ s, Refl (f s)) :
    (∀ z, z ∈ pairsU nd.1 nd.2.length (nd.2.map f) ↔ z ∈ Graph.step (absNode n m nd) L) ∧
      Refl (pairsU nd.1 nd.2.length (nd.2.map f)) := by
  have hP : ∀ k < nd.2.length, ∀ p ∈ rel (nd.2.map f) k, (p.1, p.1) ∈ rel (nd.2.map f) k := by
    intro k hk p hp
    rw [rel_map hk] at *
    exact hr _ p hp
  constructor
  · intro z
    rw [mem_pairsU hv hP]
    constructor
    · rintro ⟨u, v, h, rfl⟩
      refine ⟨(List.range nd.2.length).map fun k => (u k, v k), ?_, ?_⟩
      · rw [List.forall₂_iff_get]
        refine ⟨by simp [absNode], fun k h1 h2 => ?_⟩
        have hk : k < nd.2.length := by simpa using h1
        have := h k hk
        rw [rel_map hk, hf] at this
        simpa [absNode] using this
      · simp only [absNode, List.map_map, List.length_map, List.length_range, Function.comp_def]
        have e : ∀ w : ℕ → ℕ, outcome .unique nd.1 nd.2.length w =
            outcome .unique nd.1 nd.2.length (pt ((List.range nd.2.length).map w)) := fun w =>
          outcome_congr fun k hk => by simp [pt, List.getD_eq_getElem?_getD, hk]
        rw [← e, ← e]
    · rintro ⟨w, hw, rfl⟩
      rw [List.forall₂_iff_get] at hw
      obtain ⟨hl, hw⟩ := hw
      have hl' : w.length = nd.2.length := by simpa [absNode] using hl
      refine ⟨pt (w.map Prod.fst), pt (w.map Prod.snd), fun k hk => ?_, ?_⟩
      · have hk' : k < w.length := by omega
        have := hw k hk' (by simpa [absNode] using hk)
        rw [rel_map hk, hf]
        simpa [absNode, pt, List.getD_eq_getElem?_getD, hk'] using this
      · simp only [absNode, List.length_map, hl']
  · intro p hp
    rw [mem_pairsU hv hP] at *
    obtain ⟨u, v, h, rfl⟩ := hp
    exact ⟨u, u, fun k hk => hP k hk _ (h k hk), rfl⟩

/-- All tables: the algorithm computes the sets `P_t`. -/
theorem pairsL_spec {B : List (List ℕ)} {m : ℕ} (i : Fin B.length) (G : List GNode) (hm : G.length ≤ m)
    (hv : ∀ nd ∈ G, Valid .unique nd.1 nd.2.length) (j : ℕ) :
    (∀ z, z ∈ (pairsL B i G).getD j [(0, 0)] ↔
      z ∈ (Graph.pairs 0 (G.map (absNode B.length m)) (Graph.freePairs (boxOf B) i)).getD j {(0, 0)}) ∧
    Refl ((pairsL B i G).getD j [(0, 0)]) := by
  induction G using List.reverseRecOn generalizing j with
  | nil =>
    have : Refl [(0, 0)] := by intro p hp; simp at hp; simp [hp]
    exact ⟨by simp [pairsL, Graph.pairs], by simpa [pairsL] using this⟩
  | append_singleton G nd ih =>
    simp only [List.length_append, List.length_singleton] at hm
    have ih' := ih (by omega) fun nd h => hv nd (by simp [h])
    rw [pairsL_concat, List.map_append, List.map_singleton, Graph.pairs_concat, Graph.getD_concat,
      Graph.getD_concat, pairsL_length, Graph.pairs_length, List.length_map]
    by_cases hj : j = G.length
    · rw [ite_eq_left hj, ite_eq_left hj]
      refine stepL_spec (hv nd (by simp)) ?_ ?_
      · rintro (k | k) z
        · by_cases hk : k < B.length
          · simp only [lookL, absSrc, Sum.elim_inl, hk, decide_true, Bool.cond_true, dite_eq_left, Graph.lookP,
              mem_freeB, Graph.freePairs, Set.mem_ofPred_eq, boxOf, ne_eq, Fin.ext_iff]
          · have e : m ≥ (Graph.pairs 0 (G.map (absNode B.length m))
                (Graph.freePairs (boxOf B) i)).length := by
              rw [Graph.pairs_length, List.length_map]; omega
            simp only [lookL, absSrc, Sum.elim_inl, hk, decide_false, Bool.cond_false, dite_eq_right,
              not_false_eq_true, Graph.lookP]
            rw [List.getD_eq_default _ _ e]
            simp
        · exact (ih' k).1 z
      · rintro (k | k)
        · by_cases hk : k < B.length
          · intro p hp
            simp only [lookL, Sum.elim_inl, hk, decide_true, Bool.cond_true, mem_freeB] at *
            exact ⟨hp.1, hp.1, fun _ => trivial⟩
          · intro p hp
            simp only [lookL, Sum.elim_inl, hk, decide_false, Bool.cond_false, List.mem_singleton] at *
            rw [hp]
        · exact (ih' k).2
    · rw [ite_eq_right hj, ite_eq_right hj]
      exact ih' j

theorem mem_hatU {I : GInst} (hv : GValid I) (i : Fin I.2.length) :
    (i : ℕ) ∈ hatU I ↔ i ∈ Graph.hatEss 0 (absGraph I) (boxOf I.2) := by
  have h := (pairsL_spec (B := I.2) (m := I.1.length) i I.1 le_rfl hv.2 (I.1.length - 1)).1
  simp only [hatU, List.mem_filter, List.mem_range, i.2, true_and, List.any_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, Graph.hatEss, Set.mem_ofPred_eq]
  rw [Graph.getLastD_eq_getD, Graph.getLastD_eq_getD, pairsL_length, Graph.pairs_length, absGraph,
    List.length_map]
  exact exists_congr fun z => and_congr_left fun _ => h z

/-- Members of a list that is built by appending. -/
theorem mem_foldl_append {β γ : Type} (F : List γ → β → γ) (l : List β) : ∀ (o : List γ) (c : γ),
    c ∈ l.foldl (fun s b => s ++ [F s b]) o → c ∈ o ∨ ∃ s, ∃ b ∈ l, c = F s b := by
  induction l with
  | nil => intro o c h; exact Or.inl h
  | cons b l ih =>
    intro o c h
    rcases ih _ c h with h | ⟨s, b', hb', e⟩
    · rcases List.mem_append.1 h with h | h
      · exact Or.inl h
      · exact Or.inr ⟨o, b, by simp, List.mem_singleton.1 h⟩
    · exact Or.inr ⟨s, b', by simp [hb'], e⟩

theorem length_foldl_append {β γ : Type} (F : List γ → β → γ) (l : List β) : ∀ (o : List γ),
    (l.foldl (fun s b => s ++ [F s b]) o).length = o.length + l.length := by
  induction l with
  | nil => intro o; rfl
  | cons b l ih => intro o; rw [List.foldl_cons, ih]; simp; omega

theorem sz_table_le {nd : GNode} {G : List GNode} (h : nd ∈ G) : sz nd.1 ≤ sz G := by
  have h1 := sz_le_of_mem h
  obtain ⟨T, s⟩ := nd
  simp only [sz_prod] at *; omega

/-- Folds that append one element of bounded size per node run in polynomial time. -/
theorem PolyTime.foldl_append {α γ : Type} [Enc α] [Enc γ] {f : α → List GNode}
    {F : α → List γ → GNode → γ} (hf : PolyTime f)
    (hF : PolyTime fun p : GNode × (α × List γ) => F p.2.1 p.2.2 p.1) {M : α → ℕ} (hM : PolySize M)
    (hb : ∀ a s, ∀ nd ∈ f a, sz (F a s nd) ≤ M a) :
    PolyTime fun a => (f a).foldl (fun s nd => s ++ [F a s nd]) [] := by
  refine foldl (h := fun a s nd => s ++ [F a s nd]) hf (by fun_prop)
    (append (by fun_prop) (cons hF (by fun_prop)))
    (S := fun a => sz (f a) * (M a + 1) + 1)
    ((hf.size.mul (hM.add (PolySize.const 1))).add (PolySize.const 1)) fun a l hl => ?_
  refine (sz_list_le _ (M a) fun c hc => ?_).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ ?_) 1)
  · rcases mem_foldl_append _ _ _ _ hc with h | ⟨s, nd, hnd, rfl⟩
    · simp at h
    · exact hb a s nd (hl.subset hnd)
  · rw [length_foldl_append]
    have := hl.length_le.trans (length_lt_sz (f a)).le
    simpa using this

@[fun_prop]
theorem PolyTime.lookL {α : Type} [Enc α] {B : α → List (List ℕ)} {i : α → ℕ}
    {ps : α → List (List (ℕ × ℕ))} {s : α → ℕ ⊕ ℕ} (hB : PolyTime B) (hi : PolyTime i)
    (hp : PolyTime ps) (hs : PolyTime s) : PolyTime fun a => lookL (B a) (i a) (ps a) (s a) :=
  sumElim (g := fun a k => bif decide (k < (B a).length) then Staleness.freeB (B a) (i a) k else [(0, 0)])
    (h := fun a j => (ps a).getD j [(0, 0)]) hs (by fun_prop) (by fun_prop)

theorem pairsL_poly : PolyTime fun p : GInst × ℕ => pairsL p.1.2 p.2 p.1.1 := by
  have hs : PolySize fun p : GInst × ℕ => sz p.1.1 := PolySize.size.mono fun p => by
    obtain ⟨⟨G, B⟩, i⟩ := p; simp only [sz_prod]; omega
  have c := fun n => PolySize.const (α := GInst × ℕ) n
  refine PolyTime.foldl_append (F := fun (p : GInst × ℕ) ps nd => stepL p.1.2 p.2 ps nd)
    (M := fun p => (sz p.1.1 * sz p.1.1 + 2 * sz p.1.1 + 1) * (2 * sz p.1.1 + 2) + 1)
    (by fun_prop) ?_
    (((((hs.mul hs).add ((c 2).mul hs)).add (c 1)).mul (((c 2).mul hs).add (c 2))).add (c 1)) ?_
  · unfold stepL; fun_prop
  · intro p ps nd hnd
    have h := sz_table_le hnd
    refine (sz_pairsU _ _ _).trans ?_
    have h2 := Nat.mul_le_mul h h
    exact Nat.add_le_add_right (Nat.mul_le_mul (by omega) (by omega)) 1

theorem hatU_poly : PolyTime hatU := by
  have := pairsL_poly
  unfold hatU; fun_prop

/-- **Theorem 5 (c).** If all tables have hit policy Unique, the propagated set can be computed in
polynomial time. -/
theorem hatEss_polyTime : ∃ e : GInst → List ℕ, PolyTime e ∧ ∀ I, GValid I →
    ∀ i : Fin I.2.length, (i : ℕ) ∈ e I ↔ i ∈ Graph.hatEss 0 (absGraph I) (boxOf I.2) :=
  ⟨hatU, hatU_poly, fun _ hv i => mem_hatU hv i⟩

/-! ### Evaluation of a graph -/

/-- The value of a source. -/
def lookV (n : ℕ) (x : ℕ → ℕ) (vs : List ℕ) (s : ℕ ⊕ ℕ) : ℕ :=
  Sum.elim (fun k => bif decide (k < n) then x k else 0) (fun j => vs.getD j 0) s

/-- The outcome of a table. -/
def evalNode (n : ℕ) (x : ℕ → ℕ) (vs : List ℕ) (nd : GNode) : ℕ :=
  outcome .unique nd.1 nd.2.length (pt (nd.2.map (lookV n x vs)))

/-- The outcomes of all tables. -/
def valsL (n : ℕ) (G : List GNode) (x : ℕ → ℕ) : List ℕ :=
  G.foldl (fun vs nd => vs ++ [evalNode n x vs nd]) []

theorem valsL_concat (n : ℕ) (G : List GNode) (nd : GNode) (x : ℕ → ℕ) :
    valsL n (G ++ [nd]) x = valsL n G x ++ [evalNode n x (valsL n G x) nd] := by
  simp [valsL]

theorem valsL_length (n : ℕ) (G : List GNode) (x : ℕ → ℕ) : (valsL n G x).length = G.length := by
  rw [valsL, length_foldl_append]; simp

theorem vals_abs {n m : ℕ} (G : List GNode) (hm : G.length ≤ m) (x : Fin n → ℕ) :
    Graph.vals 0 (G.map (absNode n m)) x = valsL n G (ext x) := by
  induction G using List.reverseRecOn with
  | nil => rfl
  | append_singleton G nd ih =>
    simp only [List.length_append, List.length_singleton] at hm
    rw [List.map_append, List.map_singleton, Graph.vals_concat, ih (by omega), valsL_concat]
    congr 2
    have : (absNode n m nd).src.map (Graph.look 0 x (valsL n G (ext x))) =
        nd.2.map (lookV n (ext x) (valsL n G (ext x))) := by
      simp only [absNode, List.map_map]
      refine List.map_congr_left ?_
      rintro (k | k) _
      · by_cases hk : k < n
        · simp [absSrc, Graph.look, lookV, hk, ext]
        · have e : (valsL n G (ext x)).length ≤ m := by rw [valsL_length]; omega
          simp only [Function.comp, absSrc, lookV, dite_eq_right hk, Graph.look, Sum.elim_inl, hk,
            decide_false, Bool.cond_false]
          exact List.getD_eq_default _ _ e
      · rfl
    rw [this, evalNode]
    simp [absNode]

/-- The outcome of the top decision. -/
def topL (I : GInst) (x : ℕ → ℕ) : ℕ := (valsL I.2.length I.1 x).getLastD 0

theorem graphFn_eq (I : GInst) (x : Fin I.2.length → ℕ) : graphFn I x = topL I (ext x) := by
  rw [graphFn, Graph.top, absGraph, vals_abs _ le_rfl, topL]

theorem valsL_congr {n : ℕ} {x y : ℕ → ℕ} (h : ∀ k < n, x k = y k) (G : List GNode) :
    valsL n G x = valsL n G y := by
  have : lookV n x = lookV n y := by
    funext vs s
    rcases s with k | k
    · by_cases hk : k < n <;> simp [lookV, hk, h k]
    · rfl
  simp only [valsL, evalNode, this]

theorem gsafe_iff {I : GInst} : GSafe I ↔
    ∀ p q : ℕ → ℕ, (∀ k < I.2.length, p k ∈ side I.2 k ∧ q k ∈ side I.2 k) → topL I p = topL I q := by
  constructor
  · intro H p q hpq
    have := H (fun k => p k) (fun k => (hpq k k.2).1) (fun k => q k) (fun k => (hpq k k.2).2)
    rw [graphFn_eq, graphFn_eq, topL, topL,
      valsL_congr (y := p) fun k hk => ext_lt (fun k : Fin I.2.length => p k) hk,
      valsL_congr (y := q) fun k hk => ext_lt (fun k : Fin I.2.length => q k) hk] at this
    exact this
  · intro H p hp q hq
    rw [graphFn_eq, graphFn_eq]
    refine H _ _ fun k hk => ?_
    rw [ext_lt _ hk, ext_lt _ hk]
    exact ⟨hp ⟨k, hk⟩, hq ⟨k, hk⟩⟩

theorem sz_outcome (T : Table) (n : ℕ) (x : ℕ → ℕ) : sz (outcome .unique T n x) ≤ sz T := by
  have hd : sz T.2.1 ≤ sz T := by
    obtain ⟨c, d, e⟩ := T; simp only [sz_prod]; omega
  have hr : ∀ r ∈ T.1, sz r.2 ≤ sz T := by
    intro r hr
    have h1 := sz_le_of_mem hr
    obtain ⟨a, b⟩ := r
    obtain ⟨c, d⟩ := T
    simp only [sz_prod] at *; omega
  show sz ((hits T n x).headD T.2.1) ≤ sz T
  cases h : hits T n x with
  | nil => exact hd
  | cons o l =>
    have : o ∈ hits T n x := by rw [h]; simp
    obtain ⟨r, hr', rfl⟩ := List.mem_map.1 this
    exact hr r (List.mem_filter.1 hr').1

@[fun_prop]
theorem PolyTime.lookV {α : Type} [Enc α] {n : α → ℕ} {x vs : α → List ℕ} {s : α → ℕ ⊕ ℕ}
    (hn : PolyTime n) (hx : PolyTime x) (hv : PolyTime vs) (hs : PolyTime s) :
    PolyTime fun a => lookV (n a) (pt (x a)) (vs a) (s a) :=
  sumElim (g := fun a k => bif decide (k < n a) then (x a).getD k 0 else 0)
    (h := fun a j => (vs a).getD j 0) hs (by fun_prop) (by fun_prop)

theorem topL_poly {α : Type} [Enc α] {f : α → GInst} {g : α → List ℕ} (hf : PolyTime f)
    (hg : PolyTime g) : PolyTime fun a => topL (f a) (pt (g a)) := by
  have h : PolyTime fun p : GInst × List ℕ => valsL p.1.2.length p.1.1 (pt p.2) := by
    have hs : PolySize fun p : GInst × List ℕ => sz p.1.1 := PolySize.size.mono fun p => by
      obtain ⟨⟨G, B⟩, i⟩ := p; simp only [sz_prod]; omega
    refine PolyTime.foldl_append (F := fun (p : GInst × List ℕ) vs nd =>
      evalNode p.1.2.length (pt p.2) vs nd) (by fun_prop) ?_ hs ?_
    · exact PolyTime.outcome .unique (by fun_prop) (by fun_prop) (PolyTime.map
        (g := fun (p : GNode × ((GInst × List ℕ) × List ℕ)) s =>
          lookV p.2.1.1.2.length (pt p.2.1.2) p.2.2 s) (by fun_prop)
        (PolyTime.lookV (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)))
    · intro p vs nd hnd
      exact (sz_outcome _ _ _).trans (sz_table_le hnd)
  have h2 := h.comp (f := fun a => (f a, g a)) (by fun_prop)
  exact h2.getLastD (.const 0)

/-! ### Membership in coNP -/

/-- The test of `GValid`. -/
def gvalidB (I : GInst) : Bool :=
  ((List.range I.1.length).all fun j => (I.1.getD j (([], (0, [])), [])).2.all fun s =>
    Sum.elim (fun k => decide (k < I.2.length)) (fun i => decide (i < j)) s) &&
  I.1.all fun nd => validB .unique nd.1 nd.2.length

theorem gvalidB_iff (I : GInst) : gvalidB I = true ↔ GValid I := by
  simp only [gvalidB, GValid, Bool.and_eq_true, List.all_eq_true, List.mem_range, validB_iff]
  refine and_congr_left fun _ => forall_congr' fun j => forall_congr' fun _ => forall_congr' fun s =>
    forall_congr' fun _ => ?_
  rcases s with k | k <;> simp [SrcOk]

theorem gvalidB_poly : PolyTime gvalidB := by
  have h1 : PolyTime fun p : (GInst × ℕ) × (ℕ ⊕ ℕ) =>
      Sum.elim (fun k => decide (k < p.1.1.2.length)) (fun i => decide (i < p.1.2)) p.2 :=
    .sumElim (g := fun (p : (GInst × ℕ) × (ℕ ⊕ ℕ)) k => decide (k < p.1.1.2.length))
      (h := fun (p : (GInst × ℕ) × (ℕ ⊕ ℕ)) i => decide (i < p.1.2))
      (by fun_prop) (by fun_prop) (by fun_prop)
  have h2 : PolyTime fun p : GInst × ℕ => (p.1.1.getD p.2 (([], (0, [])), [])).2.all fun s =>
      Sum.elim (fun k => decide (k < p.1.2.length)) (fun i => decide (i < p.2)) s :=
    .all (g := fun (p : GInst × ℕ) s => Sum.elim (fun k => decide (k < p.1.2.length))
        (fun i => decide (i < p.2)) s)
      (by fun_prop) h1
  exact .and (.all (g := fun (I : GInst) j => (I.1.getD j (([], (0, [])), [])).2.all fun s =>
      Sum.elim (fun k => decide (k < I.2.length)) (fun i => decide (i < j)) s) (by fun_prop) h2)
    (by fun_prop)

def grefute (p : GInst × List ℕ) : Bool :=
  ((List.range p.1.2.length).all fun k => decide (p.2.getD k 0 ∈ side p.1.2 k) &&
    decide (p.2.getD (p.1.2.length + k) 0 ∈ side p.1.2 k)) &&
  !decide (topL p.1 (pt p.2) = topL p.1 (pt (p.2.drop p.1.2.length)))

theorem grefute_poly : PolyTime grefute := by
  have h1 : PolyTime fun p : GInst × List ℕ => topL p.1 (pt p.2) := topL_poly (by fun_prop) (by fun_prop)
  have h2 : PolyTime fun p : GInst × List ℕ => topL p.1 (pt (p.2.drop p.1.2.length)) :=
    topL_poly (by fun_prop) (by fun_prop)
  unfold grefute; fun_prop

theorem gsafe_inCoNP {C : GInst → Bool} (hC : PolyTime C) : InCoNP fun I => C I = true ∧ GSafe I := by
  refine inNP_of_nats (fun p => !C p.1 || grefute p)
    ((hC.comp PolyTime.fst').not.or grefute_poly) (2 * X * (X + 1) + 1) ?_ ?_
  · rintro I l hl ⟨h1, h2⟩
    rw [h1, Bool.not_true, Bool.false_or, grefute, Bool.and_eq_true] at hl
    simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', decide_eq_false_iff_not] at hl
    refine hl.2 (gsafe_iff.1 h2 _ _ fun k hk => ⟨(hl.1 k hk).1, ?_⟩)
    have := (hl.1 k hk).2
    simpa [pt, List.getD_eq_getElem?_getD] using this
  · intro I hI
    cases hc : C I with
    | false => exact ⟨[], by simp, by simp [hc]⟩
    | true =>
      have : ¬ GSafe I := fun hs => hI ⟨hc, hs⟩
      rw [gsafe_iff] at this
      push Not at this
      obtain ⟨p, q, h1, h2⟩ := this
      refine ⟨(List.range I.2.length).map p ++ (List.range I.2.length).map q, ?_, ?_⟩
      · refine (sz_points h1).trans ?_
        have h3 : sz I.2 ≤ sz I := by obtain ⟨T, B⟩ := I; simp only [sz_prod]; omega
        simp only [eval_add, eval_mul, eval_ofNat, eval_X, eval_one]
        exact Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul_left _ h3) (by omega)) 1
      · simp only [hc, Bool.not_true, Bool.false_or, grefute, Bool.and_eq_true, List.all_eq_true,
          List.mem_range, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
        refine ⟨fun k hk => ⟨?_, ?_⟩, ?_⟩
        · rw [pt_append_left hk]; exact (h1 k hk).1
        · rw [pt_append_right hk]; exact (h1 k hk).2
        · have e1 : ∀ k < I.2.length, pt ((List.range I.2.length).map p ++
              (List.range I.2.length).map q) k = p k := fun k hk => pt_append_left hk p q
          have e2 : ∀ k < I.2.length, pt (((List.range I.2.length).map p ++
              (List.range I.2.length).map q).drop I.2.length) k = q k := by
            intro k hk; simp [pt, List.getD_eq_getElem?_getD, hk]
          simp only [topL] at h2 ⊢
          rwa [valsL_congr e1, valsL_congr e2]

/-! ### Theorem 5 (d): hardness -/

/-- The table of a clause: one rule, which matches the assignment that makes the clause false.  The
outcome 1 stands for false and 2 for true, since 0 is `null`. -/
def clauseNode (c : Clause) : GNode :=
  (([([[falsify c.1], [falsify c.2.1], [falsify c.2.2]], 1)], (2, [])),
    [.inl (c.1.1 + 1), .inl (c.2.1.1 + 1), .inl (c.2.2.1 + 1)])

/-- The table that combines the result so far with the one of clause `k`. -/
def andNode (k : ℕ) : GNode := (([([[2], [2]], 2)], (1, [])), [.inr (2 * k), .inr (2 * k + 1)])

/-- The table for the extra input. -/
def extraNode : GNode := (([([[1]], 2)], (1, [])), [.inl 0])

/-- The graph for the first `m` clauses. -/
def gnodes (φ : List Clause) (m : ℕ) : List GNode :=
  extraNode :: (List.range m).flatMap fun k =>
    [clauseNode (φ.getD k ((0, false), ((0, false), (0, false)))), andNode k]

/-- The instance for a formula. -/
def gred (φ : List Clause) : GInst :=
  (gnodes φ φ.length, List.replicate (numVars φ + 1) [0, 1])

theorem gred_poly : PolyTime gred := by
  unfold gred gnodes clauseNode andNode extraNode falsify numVars; fun_prop

theorem gnodes_succ (φ : List Clause) (m : ℕ) : gnodes φ (m + 1) =
    (gnodes φ m ++ [clauseNode (φ.getD m ((0, false), ((0, false), (0, false))))]) ++ [andNode m] := by
  simp [gnodes, List.range_succ]

theorem gnodes_length (φ : List Clause) (m : ℕ) : (gnodes φ m).length = 2 * m + 1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [gnodes_succ, List.length_append, List.length_append, ih]; simp; omega

theorem getD_mem {α : Type} {l : List α} {k : ℕ} (h : k < l.length) (d : α) : l.getD k d ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; exact List.getElem_mem h

/-- A table with one rule. -/
theorem outcome_single (r : Rule) (d : ℕ) (n : ℕ) (x : ℕ → ℕ) :
    outcome .unique ([r], (d, [])) n x = if matches' n r x = true then r.2 else d := by
  cases h : matches' n r x <;> simp [outcome, hits, h]

theorem falsify_iff {x : ℕ → ℕ} {l : Lit} (hx : x (l.1 + 1) = 0 ∨ x (l.1 + 1) = 1) :
    x (l.1 + 1) = falsify l ↔ ¬ Lit.Holds (fun i => decide (x (i + 1) = 1)) l := by
  obtain ⟨i, b⟩ := l
  rcases hx with h | h <;> cases b <;> simp_all [falsify, Lit.Holds]

instance (a : ℕ → Bool) (c : Clause) : Decidable (Clause.Holds a c) := by
  unfold Clause.Holds Lit.Holds; infer_instance

/-- The outcome of the graph for the first `m` clauses. -/
theorem gnodes_val (φ : List Clause) {x : ℕ → ℕ} (hx : ∀ k < numVars φ + 1, x k = 0 ∨ x k = 1) (m : ℕ)
    (hm : m ≤ φ.length) : (valsL (numVars φ + 1) (gnodes φ m) x).getD (2 * m) 0 =
      if x 0 = 1 ∧ ∀ k < m, Clause.Holds (fun i => decide (x (i + 1) = 1))
        (φ.getD k ((0, false), ((0, false), (0, false)))) then 2 else 1 := by
  classical
  induction m with
  | zero =>
    have : valsL (numVars φ + 1) (gnodes φ 0) x = [if x 0 = 1 then 2 else 1] := by
      simp only [valsL, gnodes, List.range_zero, List.flatMap_nil, List.foldl_cons, List.foldl_nil,
        List.nil_append, evalNode, extraNode, outcome_single]
      congr 1
      refine if_congr ?_ rfl rfl
      rw [matches_iff]
      simp [side, pt, lookV]
    rw [this]; simp
  | succ m ih =>
    have ih' := ih (by omega)
    have hc := getD_mem (show m < φ.length by omega) ((0, false), ((0, false), (0, false)))
    set c := φ.getD m ((0, false), ((0, false), (0, false))) with hcd
    obtain ⟨b1, b2, b3⟩ := lt_numVars hc
    have hlen : (valsL (numVars φ + 1) (gnodes φ m) x).length = 2 * m + 1 := by
      rw [valsL_length, gnodes_length]
    -- the clause
    have h1 : evalNode (numVars φ + 1) x (valsL (numVars φ + 1) (gnodes φ m) x) (clauseNode c) =
        if Clause.Holds (fun i => decide (x (i + 1) = 1)) c then 2 else 1 := by
      have e : matches' 3 ([[falsify c.1], [falsify c.2.1], [falsify c.2.2]], 1)
          (pt [x (c.1.1 + 1), x (c.2.1.1 + 1), x (c.2.2.1 + 1)]) = true ↔
          ¬ Clause.Holds (fun i => decide (x (i + 1) = 1)) c := by
        rw [Clause.Holds, not_or, not_or, ← falsify_iff (hx _ (by omega)),
          ← falsify_iff (hx _ (by omega)), ← falsify_iff (hx _ (by omega)), matches_iff]
        constructor
        · intro h
          exact ⟨by simpa [side, pt] using h 0 (by omega), by simpa [side, pt] using h 1 (by omega),
            by simpa [side, pt] using h 2 (by omega)⟩
        · rintro ⟨h1, h2, h3⟩ k hk
          interval_cases k <;> simp [side, pt, h1, h2, h3]
      have e2 : evalNode (numVars φ + 1) x (valsL (numVars φ + 1) (gnodes φ m) x) (clauseNode c) =
          outcome .unique ([([[falsify c.1], [falsify c.2.1], [falsify c.2.2]], 1)], (2, [])) 3
            (pt [x (c.1.1 + 1), x (c.2.1.1 + 1), x (c.2.2.1 + 1)]) := by
        simp [evalNode, clauseNode, lookV, b1, b2, b3]
      rw [e2, outcome_single]
      by_cases h : Clause.Holds (fun i => decide (x (i + 1) = 1)) c
      · rw [ite_eq_right (fun h' => e.1 h' h), ite_eq_left h]
      · rw [ite_eq_left (e.2 h), ite_eq_right h]
    rw [gnodes_succ, ← hcd, valsL_concat, valsL_concat, h1]
    rw [List.getD_append_right _ _ _ _ (by simp [hlen]; omega)]
    have h2 : 2 * (m + 1) - (valsL (numVars φ + 1) (gnodes φ m) x ++
        [if Clause.Holds (fun i => decide (x (i + 1) = 1)) c then 2 else 1]).length = 0 := by
      simp [hlen]; omega
    rw [h2, List.getD_cons_zero]
    have e3 : ∀ u w : ℕ, matches' 2 ([[2], [2]], 2) (pt [u, w]) = true ↔ u = 2 ∧ w = 2 := by
      intro u w
      rw [matches_iff]
      constructor
      · intro h
        exact ⟨by simpa [side, pt] using h 0 (by omega), by simpa [side, pt] using h 1 (by omega)⟩
      · rintro ⟨rfl, rfl⟩ k hk
        interval_cases k <;> simp [side, pt]
    have e4 : ∀ (vs : List ℕ) (w : ℕ), vs.length = 2 * m + 1 →
        evalNode (numVars φ + 1) x (vs ++ [w]) (andNode m) =
          if vs.getD (2 * m) 0 = 2 ∧ w = 2 then 2 else 1 := by
      intro vs w hvs
      have a1 : (vs ++ [w]).getD (2 * m) 0 = vs.getD (2 * m) 0 := List.getD_append _ _ _ _ (by omega)
      have a2 : (vs ++ [w]).getD (2 * m + 1) 0 = w := by
        rw [List.getD_append_right _ _ _ _ (by omega), hvs]; simp
      have a3 : evalNode (numVars φ + 1) x (vs ++ [w]) (andNode m) =
          outcome .unique ([([[2], [2]], 2)], (1, [])) 2 (pt [vs.getD (2 * m) 0, w]) := by
        simp only [evalNode, andNode, lookV, List.map_cons, List.map_nil, Sum.elim_inr, a1, a2]
        rfl
      rw [a3, outcome_single]
      exact if_congr (e3 _ _) rfl rfl
    rw [e4 _ _ hlen, ih']
    refine if_congr ?_ rfl rfl
    have q1 : ∀ P : Prop, [Decidable P] → ((if P then 2 else 1) = 2 ↔ P) := by
      intro P _; split_ifs with h <;> simp [h]
    rw [q1, q1, and_assoc]
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨h3, h4⟩ k hk
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | rfl
      · exact h3 k h
      · exact h4
    · intro h; exact ⟨fun k hk => h k (by omega), h m (by omega)⟩

theorem gred_spec (φ : List Clause) : GSafe (gred φ) ↔ ¬ Sat3 φ := by
  classical
  have hlen : (gred φ).2.length = numVars φ + 1 := by simp [gred]
  have hbox : ∀ k < numVars φ + 1, side (gred φ).2 k = [0, 1] := fun k hk => side_replicate hk _
  have hout : ∀ x : ℕ → ℕ, (∀ k < numVars φ + 1, x k ∈ [0, 1]) → topL (gred φ) x =
      if x 0 = 1 ∧ ∀ c ∈ φ, Clause.Holds (fun i => decide (x (i + 1) = 1)) c then 2 else 1 := by
    intro x hx
    have := gnodes_val φ (fun k hk => bit_cases (hx k hk)) φ.length le_rfl
    rw [topL, hlen, Graph.getLastD_eq_getD, valsL_length, show (gred φ).1 = gnodes φ φ.length from rfl,
      gnodes_length, Nat.add_sub_cancel, this]
    refine if_congr (and_congr_right fun _ => ?_) rfl rfl
    constructor
    · intro h c hc
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
      have := h k hk
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at this
    · intro h k hk; exact h _ (getD_mem hk _)
  rw [gsafe_iff, hlen]
  constructor
  · rintro hs ⟨a, ha⟩
    let x : ℕ → ℕ → ℕ := fun z k => if k = 0 then z else if a (k - 1) then 1 else 0
    have hx : ∀ z ≤ 1, ∀ k < numVars φ + 1, x z k ∈ [0, 1] := by
      intro z hz k _
      simp only [x]; split_ifs <;> simp; omega
    have hax : ∀ z, (fun i => decide (x z (i + 1) = 1)) = a := by
      intro z; funext i; cases hai : a i <;> simp [x, hai]
    have := hs (x 1) (x 0) fun k hk => by
      rw [hbox k hk]; exact ⟨hx 1 le_rfl k hk, hx 0 (by omega) k hk⟩
    rw [hout _ (hx 1 le_rfl), hout _ (hx 0 (by omega)), hax, hax, ite_eq_left ⟨by simp [x], ha⟩,
      ite_eq_right (by simp [x])] at this
    simp at this
  · intro hs p q hpq
    have key : ∀ x : ℕ → ℕ, (∀ k < numVars φ + 1, x k ∈ [0, 1]) → topL (gred φ) x = 1 := by
      intro x hx
      rw [hout x hx, ite_eq_right]
      rintro ⟨_, h⟩
      exact hs ⟨_, h⟩
    rw [key p fun k hk => hbox k hk ▸ (hpq k hk).1, key q fun k hk => hbox k hk ▸ (hpq k hk).2]

theorem valid_single (r : Rule) (d : ℕ × List ℕ) (n : ℕ) : Valid .unique ([r], d) n :=
  List.pairwise_singleton _ _

theorem mem_gnodes {φ : List Clause} {m : ℕ} {nd : GNode} (h : nd ∈ gnodes φ m) :
    nd = extraNode ∨ (∃ c, nd = clauseNode c) ∨ ∃ k, nd = andNode k := by
  simp only [gnodes, List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false] at h
  rcases h with h | ⟨k, _, h | h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨_, h⟩)
  · exact Or.inr (Or.inr ⟨k, h⟩)

theorem gred_valid (φ : List Clause) : GValid (gred φ) := by
  constructor
  · have hlen : (gred φ).2.length = numVars φ + 1 := by simp [gred]
    rw [hlen]
    have key : ∀ m ≤ φ.length, ∀ j < (gnodes φ m).length,
        ∀ s ∈ ((gnodes φ m).getD j (([], (0, [])), [])).2, SrcOk (numVars φ + 1) j s := by
      intro m
      induction m with
      | zero =>
        intro _ j hj s hs
        obtain rfl : j = 0 := by simpa [gnodes] using hj
        have : s = .inl 0 := by simpa [gnodes, extraNode] using hs
        simp [this, SrcOk]
      | succ m ih =>
        intro hm j hj s hs
        obtain ⟨b1, b2, b3⟩ := lt_numVars
          (getD_mem (show m < φ.length by omega) ((0, false), ((0, false), (0, false))))
        have hl := gnodes_length φ m
        rw [gnodes_length] at hj
        rw [gnodes_succ, Graph.getD_concat, Graph.getD_concat, List.length_append, hl] at hs
        split_ifs at hs with h1 h2
        · have : s = .inr (2 * m) ∨ s = .inr (2 * m + 1) := by simpa [andNode] using hs
          simp only [List.length_singleton] at h1
          rcases this with rfl | rfl <;> simp only [SrcOk, Sum.elim_inr] <;> omega
        · simp only [clauseNode, List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl | rfl <;> simp only [SrcOk, Sum.elim_inl] <;> omega
        · simp only [List.length_singleton] at h1
          exact ih (by omega) j (by omega) s hs
    exact key φ.length le_rfl
  · intro nd h
    rcases mem_gnodes h with rfl | ⟨c, rfl⟩ | ⟨k, rfl⟩ <;> exact valid_single _ _ _

theorem gred_three (φ : List Clause) : ∀ nd ∈ (gred φ).1, nd.2.length ≤ 3 := by
  intro nd h
  rcases mem_gnodes h with rfl | ⟨c, rfl⟩ | ⟨k, rfl⟩ <;> simp [extraNode, clauseNode, andNode]

/-- The instance is legal: a non-empty box, and a legal graph of tables with hit policy Unique. -/
def GLegal (I : GInst) : Prop := BoxOk I.2 ∧ GValid I

def glegalB (I : GInst) : Bool := boxOkB I.2 && gvalidB I

theorem glegalB_iff (I : GInst) : glegalB I = true ↔ GLegal I := by
  rw [glegalB, Bool.and_eq_true, boxOkB_iff, gvalidB_iff, GLegal]

theorem glegalB_poly : PolyTime glegalB := .and (by fun_prop) gvalidB_poly

theorem gred_legal (φ : List Clause) : GLegal (gred φ) := ⟨boxOk_replicate _, gred_valid φ⟩

/-- The decision problem of Theorem 5 (d): the instance is legal and the box is safe. -/
def GSAFE (I : GInst) : Prop := GLegal I ∧ GSafe I

/-- **Theorem 5 (d).** Deciding whether a box is safe for a graph of tables with hit policy Unique is
coNP-complete. -/
theorem graph_safe_coNPComplete : CoNPComplete GSAFE := by
  refine ⟨(gsafe_inCoNP glegalB_poly).congr fun I => ?_, coNPHard_of_unsat gred gred_poly fun φ => ?_⟩
  · rw [glegalB_iff]; rfl
  · rw [GSAFE, gred_spec φ]
    exact and_iff_right (gred_legal φ)

/-- **Theorem 5 (d), second half.** This holds even if every table has at most three inputs. -/
theorem graph_safe_coNPComplete_three :
    CoNPComplete fun I : GInst => (∀ nd ∈ I.1, nd.2.length ≤ 3) ∧ GSAFE I := by
  have h3 : PolyTime fun I : GInst => I.1.all fun nd => decide (nd.2.length < 4) := by fun_prop
  refine ⟨(gsafe_inCoNP (h3.and glegalB_poly)).congr fun I => ?_,
    coNPHard_of_unsat gred gred_poly fun φ => ?_⟩
  · rw [Bool.and_eq_true, glegalB_iff, and_assoc, List.all_eq_true]
    simp only [decide_eq_true_eq, Nat.lt_succ_iff]; rfl
  · rw [GSAFE, gred_spec φ]
    exact (and_iff_right (gred_three φ)).trans (and_iff_right (gred_legal φ))

end Staleness
