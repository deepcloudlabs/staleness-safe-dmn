import Staleness.Circuit

/-!
# Symbolic execution of programs

`sym b N p` executes `p` on symbolic trees.  Loops are unrolled `N` times.  If the real run takes at
most `N` time units, the result denotes the real output.
-/

namespace Staleness

abbrev St := Gates × (Heap × Vec)

/-- The vector whose only entry different from wire 0 is `w`, at position `n`. -/
def oneAt (n w : ℕ) : Vec := List.replicate n 0 ++ [w]

/-- One unrolled iteration of a loop with the body `f`. -/
def loopStep (b : ℕ) (f : St → St) (s : St) : St :=
  let r := pick b s.1 s.2.2 (s.2.1.map Prod.fst)
  let c := nonnil b r.1 s.2.1.length r.2
  let t := f (c.1, s.2)
  let m := mux b t.1 t.2.1.length c.2 t.2.2 s.2.2
  (m.1, (t.2.1, m.2))

def sym (b N : ℕ) : Prog → St → St
  | .id, s => s
  | .nil, s => (s.1, (s.2.1, []))
  | .hd, s => let r := pick b s.1 s.2.2 (s.2.1.map Prod.fst); (r.1, (s.2.1, r.2))
  | .tl, s => let r := pick b s.1 s.2.2 (s.2.1.map Prod.snd); (r.1, (s.2.1, r.2))
  | .cons p q, s =>
    let r := sym b N p s
    let t := sym b N q (r.1, (r.2.1, s.2.2))
    (t.1, (t.2.1 ++ [(r.2.2, t.2.2)], oneAt t.2.1.length 1))
  | .comp p q, s => sym b N p (sym b N q s)
  | .ite c p q, s =>
    let r := sym b N c s
    let t := sym b N p (r.1, (r.2.1, s.2.2))
    let u := sym b N q (t.1, (t.2.1, s.2.2))
    let d := nonnil b u.1 u.2.1.length r.2.2
    let m := mux b d.1 u.2.1.length d.2 t.2.2 u.2.2
    (m.1, (u.2.1, m.2))
  | .loop p, s => (loopStep b (sym b N p))^[N] s

/-- Gates and heap only grow. -/
def Ext (s s' : St) : Prop := s.1 <+: s'.1 ∧ s.2.1 <+: s'.2.1

theorem Ext.refl (s : St) : Ext s s := ⟨List.prefix_refl _, List.prefix_refl _⟩

theorem Ext.trans {s t u : St} (h : Ext s t) (h' : Ext t u) : Ext s u :=
  ⟨h.1.trans h'.1, h.2.trans h'.2⟩

theorem loopStep_ext (b : ℕ) (f : St → St) (hf : ∀ s, Ext s (f s)) (s : St) :
    Ext s (loopStep b f s) := by
  have h := hf ((nonnil b (pick b s.1 s.2.2 (s.2.1.map Prod.fst)).1 s.2.1.length
    (pick b s.1 s.2.2 (s.2.1.map Prod.fst)).2).1, s.2)
  exact ⟨(((pick_prefix _ _ _ _).trans (nonnil_prefix _ _ _ _)).trans h.1).trans (mux_prefix _ _ _ _ _ _),
    h.2⟩

theorem iterate_ext (f : St → St) (hf : ∀ s, Ext s (f s)) (n : ℕ) (s : St) : Ext s (f^[n] s) := by
  induction n with
  | zero => exact Ext.refl s
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (hf _)

theorem sym_ext (b N : ℕ) (p : Prog) : ∀ s, Ext s (sym b N p s) := by
  induction p with
  | id => exact Ext.refl
  | nil => intro s; exact ⟨List.prefix_refl _, List.prefix_refl _⟩
  | hd => intro s; exact ⟨pick_prefix _ _ _ _, List.prefix_refl _⟩
  | tl => intro s; exact ⟨pick_prefix _ _ _ _, List.prefix_refl _⟩
  | cons p q hp hq =>
    intro s
    have h1 := hp s
    have h2 := hq ((sym b N p s).1, ((sym b N p s).2.1, s.2.2))
    exact ⟨h1.1.trans h2.1, (h1.2.trans h2.2).trans (List.prefix_append _ _)⟩
  | comp p q hp hq => intro s; exact (hq s).trans (hp _)
  | ite c p q hc hp hq =>
    intro s
    have h1 := hc s
    have h2 := hp ((sym b N c s).1, ((sym b N c s).2.1, s.2.2))
    have h3 := hq ((sym b N p ((sym b N c s).1, ((sym b N c s).2.1, s.2.2))).1,
      ((sym b N p ((sym b N c s).1, ((sym b N c s).2.1, s.2.2))).2.1, s.2.2))
    exact ⟨(((h1.1.trans h2.1).trans h3.1).trans (nonnil_prefix _ _ _ _)).trans
      (mux_prefix _ _ _ _ _ _), (h1.2.trans h2.2).trans h3.2⟩
  | loop p hp => intro s; exact iterate_ext _ (loopStep_ext b _ hp) N s

section Spec

variable {b : ℕ} {W₀ : List Bool}

/-- The state denotes the tree. -/
def SDen (W₀ : List Bool) (s : St) (x : Data) : Prop := Den (run W₀ s.1) s.2.1 x s.2.2

theorem Ext.den {s s' : St} (h : Ext s s') {x : Data} {v : Vec} (hx : Den (run W₀ s.1) s.2.1 x v) :
    Den (run W₀ s'.1) s'.2.1 x v := hx.mono (run_mono h.1) h.2

theorem oneAt_rd {W : List Bool} (h0 : W[0]? = some false) {w : ℕ} {e : Bool} (hw : W[w]? = some e)
    (n k : ℕ) : rd W (oneAt n w) k = some (decide (k = n) && e) := by
  rw [rd, oneAt, List.getD_eq_getElem?_getD, List.getElem?_append]
  rcases lt_trichotomy k n with h | h | h
  · simp [h, h.ne, h0]
  · simp [h, hw]
  · have h1 : ¬ k < n := by omega
    have h2 : k - n ≠ 0 := by omega
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h2
    simp [h1, h.ne', hm, h0]

theorem hd_spec (hb : W₀.length = b) (h0 : W₀[0]? = some false) {s : St} {x : Data}
    (h : SDen W₀ s x) : SDen W₀ ((pick b s.1 s.2.2 (s.2.1.map Prod.fst)).1,
      (s.2.1, (pick b s.1 s.2.2 (s.2.1.map Prod.fst)).2)) x.hd :=
  pick_spec hb h0 Prod.fst Data.hd rfl (fun _ _ _ h _ => h) h

theorem tl_spec (hb : W₀.length = b) (h0 : W₀[0]? = some false) {s : St} {x : Data}
    (h : SDen W₀ s x) : SDen W₀ ((pick b s.1 s.2.2 (s.2.1.map Prod.snd)).1,
      (s.2.1, (pick b s.1 s.2.2 (s.2.1.map Prod.snd)).2)) x.tl :=
  pick_spec hb h0 Prod.snd Data.tl rfl (fun _ _ _ _ h => h) h

theorem loopStep_spec (hb : W₀.length = b) (h0 : W₀[0]? = some false) {f : St → St}
    (hf : ∀ s, Ext s (f s)) {s : St} {x y : Data} (h : SDen W₀ s x)
    (hstop : x.hd = .nil → y = x)
    (hstep : x.hd ≠ .nil → ∀ s, SDen W₀ s x → SDen W₀ (f s) y) :
    SDen W₀ (loopStep b f s) y := by
  have h1 := hd_spec hb h0 h
  have hc := nonnil_spec hb h0 h1
  simp only [loopStep]
  set r := pick b s.1 s.2.2 (s.2.1.map Prod.fst)
  set c := nonnil b r.1 s.2.1.length r.2
  have e1 : Ext s (c.1, s.2) :=
    ⟨(pick_prefix _ _ _ _).trans (nonnil_prefix _ _ _ _), List.prefix_refl _⟩
  have h2 : SDen W₀ (c.1, s.2) x := e1.den h
  have e2 := hf (c.1, s.2)
  refine mux_spec hb h0 (prefix_get (run_mono e2.1) hc) ?_
  by_cases hx : x.hd = .nil
  · simp only [hx, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, if_false]
    rw [hstop hx]
    exact e2.den h2
  · simp only [hx, ne_eq, not_false_eq_true, decide_true, if_true]
    exact hstep hx _ h2

theorem sym_spec (hb : W₀.length = b) (h0 : W₀[0]? = some false) (h1 : W₀[1]? = some true) (N : ℕ)
    (p : Prog) : ∀ {x y : Data} {t : ℕ}, Run p x y t → t ≤ N → ∀ s, SDen W₀ s x →
      SDen W₀ (sym b N p s) y := by
  induction p with
  | id => intro x y t h _ s hs; cases h; exact hs
  | nil =>
    intro x y t h _ s hs; cases h
    intro k
    have : (run W₀ s.1)[0]? = some false := prefix_get (prefix_run _ _) h0
    simpa [rd, sym] using this
  | hd => intro x y t h _ s hs; cases h; exact hd_spec hb h0 hs
  | tl => intro x y t h _ s hs; cases h; exact tl_spec hb h0 hs
  | cons p q hp hq =>
    intro x y t h ht s hs
    cases h with
    | @cons _ _ _ a c s1 s2 ha hc =>
      have e1 := sym_ext b N p s
      have h2 := hp ha (by omega) s hs
      have h3 := hq hc (by omega) ((sym b N p s).1, ((sym b N p s).2.1, s.2.2)) (e1.den hs)
      have e2 := sym_ext b N q ((sym b N p s).1, ((sym b N p s).2.1, s.2.2))
      simp only [sym]
      set r := sym b N p s
      set u := sym b N q (r.1, (r.2.1, s.2.2))
      refine ⟨u.2.1.length, (r.2.2, u.2.2), by simp, fun k => ?_, ?_, ?_⟩
      · have := oneAt_rd (W := run W₀ u.1) (prefix_get (prefix_run _ _) h0)
          (prefix_get (prefix_run _ _) h1) u.2.1.length k
        simpa using this
      · exact (Ext.den e2 h2).mono (List.prefix_refl _) (List.prefix_append _ _)
      · exact Den.mono (List.prefix_refl _) (List.prefix_append _ _) h3
  | comp p q hp hq =>
    intro x y t h ht s hs
    cases h with
    | comp ha hc => exact hp hc (by omega) _ (hq ha (by omega) s hs)
  | ite c p q hc hp hq =>
    intro x y t h ht s hs
    have e1 := sym_ext b N c s
    have e2 := sym_ext b N p ((sym b N c s).1, ((sym b N c s).2.1, s.2.2))
    have e3 := sym_ext b N q ((sym b N p ((sym b N c s).1, ((sym b N c s).2.1, s.2.2))).1,
      ((sym b N p ((sym b N c s).1, ((sym b N c s).2.1, s.2.2))).2.1, s.2.2))
    simp only [sym]
    cases h with
    | iteT ha hy =>
      have h2 := hc ha (by omega) s hs
      have h3 := hp hy (by omega) ((sym b N c s).1, ((sym b N c s).2.1, s.2.2)) (e1.den hs)
      set r := sym b N c s
      set t := sym b N p (r.1, (r.2.1, s.2.2))
      set u := sym b N q (t.1, (t.2.1, s.2.2))
      have h4 := nonnil_spec hb h0 (Ext.den e3 (Ext.den e2 h2))
      refine mux_spec hb h0 h4 ?_
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, decide_true, if_true]
      exact (Ext.den e3 h3).mono (run_mono (nonnil_prefix _ _ _ _)) (List.prefix_refl _)
    | iteF ha hy =>
      have h2 := hc ha (by omega) s hs
      have h3 := hq hy (by omega) ((sym b N p ((sym b N c s).1, ((sym b N c s).2.1, s.2.2))).1,
        ((sym b N p ((sym b N c s).1, ((sym b N c s).2.1, s.2.2))).2.1, s.2.2)) (e2.den (e1.den hs))
      set r := sym b N c s
      set t := sym b N p (r.1, (r.2.1, s.2.2))
      set u := sym b N q (t.1, (t.2.1, s.2.2))
      have h4 := nonnil_spec hb h0 (Ext.den e3 (Ext.den e2 h2))
      refine mux_spec hb h0 h4 ?_
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, if_false]
      exact Den.mono (run_mono (nonnil_prefix _ _ _ _)) (List.prefix_refl _) h3
  | loop p hp =>
    intro x y t h ht s hs
    have key : ∀ {q x y t}, Run q x y t → q = .loop p → t ≤ N → ∀ m, t ≤ m → ∀ s, SDen W₀ s x →
        SDen W₀ ((loopStep b (sym b N p))^[m] s) y := by
      intro q x y t h
      induction h with
      | @stop b' x hx =>
        intro _ _ m hm
        clear hm
        induction m with
        | zero => intro s hs; exact hs
        | succ m ih =>
          intro s hs
          rw [Function.iterate_succ_apply]
          exact ih _ (loopStep_spec hb h0 (sym_ext b N p) hs (fun _ => rfl)
            fun h => absurd hx h)
      | @step b' x y z t1 t2 hx hr _ _ ih =>
        intro e hN m hm s hs
        cases e
        obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        rw [Function.iterate_succ_apply]
        exact ih rfl (by omega) m (by omega) _ (loopStep_spec hb h0 (sym_ext b N p) hs
          (fun h => absurd h hx) fun _ s hs => hp hr (by omega) s hs)
      | _ => intro e; cases e
    exact key h rfl ht N ht s hs

end Spec

end Staleness
