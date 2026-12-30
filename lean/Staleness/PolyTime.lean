import Staleness.Machine

/-!
# Closure properties of polynomial time
-/

namespace Staleness

open Polynomial

/-! ### Polynomially bounded functions -/

theorem eval_mono (P : ℕ[X]) : Monotone fun n => P.eval n := by
  intro a b h
  simp only [Polynomial.eval_eq_sum, Polynomial.sum]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

/-- `g a` is bounded by a polynomial in the size of `a`. -/
def PolySize {α : Type} [Enc α] (g : α → ℕ) : Prop := ∃ P : ℕ[X], ∀ a, g a ≤ P.eval (sz a)

namespace PolySize

variable {α β : Type} [Enc α] [Enc β] {f g : α → ℕ}

theorem mono (hg : PolySize g) (h : ∀ a, f a ≤ g a) : PolySize f :=
  let ⟨P, hP⟩ := hg; ⟨P, fun a => (h a).trans (hP a)⟩

theorem const (n : ℕ) : PolySize fun _ : α => n := ⟨C n, fun a => by simp⟩

theorem size : PolySize fun a : α => sz a := ⟨X, fun a => by simp⟩

theorem add (hf : PolySize f) (hg : PolySize g) : PolySize fun a => f a + g a :=
  let ⟨P, hP⟩ := hf; let ⟨Q, hQ⟩ := hg
  ⟨P + Q, fun a => by simpa using Nat.add_le_add (hP a) (hQ a)⟩

theorem mul (hf : PolySize f) (hg : PolySize g) : PolySize fun a => f a * g a :=
  let ⟨P, hP⟩ := hf; let ⟨Q, hQ⟩ := hg
  ⟨P * Q, fun a => by simpa using Nat.mul_le_mul (hP a) (hQ a)⟩

theorem poly (P : ℕ[X]) (hf : PolySize f) : PolySize fun a => P.eval (f a) :=
  let ⟨Q, hQ⟩ := hf
  ⟨P.comp Q, fun a => by simpa using eval_mono P (hQ a)⟩

end PolySize

theorem PolyTime.size {α β : Type} [Enc α] [Enc β] {f : α → β} (hf : PolyTime f) :
    PolySize fun a => sz (f a) := by
  obtain ⟨p, P, h⟩ := hf
  refine ⟨P, fun a => ?_⟩
  obtain ⟨t, h1, h2⟩ := h a
  exact h1.size_le.trans h2

/-! ### Sizes of encodings -/

section Sizes

variable {α β : Type} [Enc α] [Enc β]

theorem sz_pos (a : α) : 0 < sz a := (enc a).size_pos

@[simp] theorem sz_prod (a : α) (b : β) : sz (a, b) = sz a + sz b + 1 := rfl

@[simp] theorem sz_nil : sz ([] : List α) = 1 := rfl

@[simp] theorem sz_cons (a : α) (l : List α) : sz (a :: l) = sz a + sz l + 1 := rfl

@[simp] theorem sz_nat (n : ℕ) : sz n = 2 * n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have : sz (n + 1) = 1 + sz n + 1 := rfl
    rw [this, ih]; ring

theorem sz_bool_le (b : Bool) : sz b ≤ 3 := by cases b <;> decide

theorem PolyTime.sz_bits' (l : List Bool) : sz l ≤ 4 * l.length + 1 := by
  induction l with
  | nil => simp
  | cons b l ih =>
    have := sz_bool_le b
    simp only [sz_cons, List.length_cons]; omega

@[simp] theorem sz_unit (u : Unit) : sz u = 1 := rfl

theorem sz_append (l m : List α) : sz (l ++ m) + 1 = sz l + sz m := by
  induction l with
  | nil => simp [Nat.add_comm]
  | cons a l ih => simp only [List.cons_append, sz_cons]; omega

theorem length_lt_sz (l : List α) : l.length < sz l := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.length_cons, sz_cons]; have := sz_pos a; omega

theorem sz_le_of_mem {a : α} {l : List α} (h : a ∈ l) : sz a < sz l := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · simp only [sz_cons]; omega
    · have := ih h; simp only [sz_cons]; omega

/-- If all elements are small, the list is small. -/
theorem sz_list_le (l : List α) (n : ℕ) (h : ∀ a ∈ l, sz a ≤ n) : sz l ≤ l.length * (n + 1) + 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := h a (by simp)
    have h2 := ih fun b hb => h b (by simp [hb])
    simp only [List.length_cons, sz_cons]
    nlinarith

theorem sz_reverse (l : List α) : sz l.reverse = sz l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have := sz_append l.reverse [a]
    simp only [List.reverse_cons, sz_cons, sz_nil] at *
    omega

theorem sz_le_of_sublist {l m : List α} (h : l.Sublist m) : sz l ≤ sz m := by
  induction h with
  | slnil => rfl
  | cons a _ ih => simp only [sz_cons]; omega
  | cons_cons a _ ih => simp only [sz_cons]; omega

end Sizes

/-! ### Basic closure properties -/

namespace PolyTime

variable {α β γ δ : Type} [Enc α] [Enc β] [Enc γ] [Enc δ]

@[fun_prop]
theorem id : PolyTime fun a : α => a := ⟨.id, X, fun a => ⟨_, .id _, by simp [sz]⟩⟩

@[fun_prop]
theorem comp {g : β → γ} {f : α → β} (hg : PolyTime g) (hf : PolyTime f) :
    PolyTime fun a => g (f a) := by
  have hs := hf.size
  obtain ⟨p, P, hp⟩ := hg
  obtain ⟨q, Q, hq⟩ := hf
  obtain ⟨R, hR⟩ := (PolySize.poly Q (PolySize.size (α := α))).add
    ((PolySize.poly P hs).add (PolySize.const 1))
  refine ⟨.comp p q, R, fun a => ?_⟩
  obtain ⟨s, h1, h2⟩ := hq a
  obtain ⟨t, h3, h4⟩ := hp (f a)
  exact ⟨_, .comp h1 h3, by have := hR a; simp only at this; omega⟩

/-- A program for the encoding is enough. -/
theorem of_enc {f : α → β} {g : γ → δ} (hg : PolyTime g) (φ : α → γ) (h1 : ∀ a, enc (φ a) = enc a)
    (h2 : ∀ a, enc (g (φ a)) = enc (f a)) : PolyTime f := by
  obtain ⟨p, P, hp⟩ := hg
  refine ⟨p, P, fun a => ?_⟩
  obtain ⟨t, h3, h4⟩ := hp (φ a)
  rw [h1, h2] at h3
  exact ⟨t, h3, by simpa [sz, h1] using h4⟩

@[fun_prop]
theorem pair {f : α → β} {g : α → γ} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun a => (f a, g a) := by
  obtain ⟨p, P, hp⟩ := hf
  obtain ⟨q, Q, hq⟩ := hg
  refine ⟨.cons p q, P + Q + 1, fun a => ?_⟩
  obtain ⟨s, h1, h2⟩ := hp a
  obtain ⟨t, h3, h4⟩ := hq a
  exact ⟨_, .cons h1 h3, by simp; omega⟩

theorem fst' : PolyTime fun p : α × β => p.1 := ⟨.hd, X, fun a => ⟨_, .hd _, by simp [sz]⟩⟩

theorem snd' : PolyTime fun p : α × β => p.2 := ⟨.tl, X, fun a => ⟨_, .tl _, by simp [sz]⟩⟩

@[fun_prop]
theorem fst {f : α → β × γ} (hf : PolyTime f) : PolyTime fun a => (f a).1 := fst'.comp hf

@[fun_prop]
theorem snd {f : α → β × γ} (hf : PolyTime f) : PolyTime fun a => (f a).2 := snd'.comp hf

theorem data_const (x : Data) : PolyTime fun _ : α => x := by
  induction x with
  | nil => exact ⟨.nil, 1, fun a => ⟨_, .nil _, by simp⟩⟩
  | cons a b ha hb =>
    obtain ⟨p, P, hp⟩ := pair ha hb
    exact ⟨p, P, hp⟩

@[fun_prop]
theorem const (b : β) : PolyTime fun _ : α => b := by
  obtain ⟨p, P, hp⟩ := data_const (α := α) (enc b)
  exact ⟨p, P, hp⟩

/-! ### Case distinctions -/

theorem ite_enc {c' : α → γ} {f g : α → β} (hc : PolyTime c') (hf : PolyTime f) (hg : PolyTime g)
    (r : α → β) (h1 : ∀ a, enc (c' a) = .nil → r a = g a) (h2 : ∀ a, enc (c' a) ≠ .nil → r a = f a) :
    PolyTime r := by
  obtain ⟨c, C, hc⟩ := hc
  obtain ⟨p, P, hp⟩ := hf
  obtain ⟨q, Q, hq⟩ := hg
  refine ⟨.ite c p q, C + P + Q + 1, fun a => ?_⟩
  obtain ⟨s, h3, h4⟩ := hc a
  obtain ⟨t, h5, h6⟩ := hp a
  obtain ⟨u, h7, h8⟩ := hq a
  cases he : enc (c' a) with
  | nil =>
    rw [he] at h3
    exact ⟨_, .iteF h3 (by rw [h1 a he]; exact h7), by simp; omega⟩
  | cons x y =>
    rw [he] at h3
    exact ⟨_, .iteT h3 (by rw [h2 a (by simp [he])]; exact h5), by simp; omega⟩

@[fun_prop]
theorem cond {c : α → Bool} {f g : α → β} (hc : PolyTime c) (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun a => bif c a then f a else g a := by
  refine ite_enc hc hf hg _ ?_ ?_ <;> intro a <;> cases h : c a <;> simp [enc]

@[fun_prop]
theorem ite {c : α → Bool} {f g : α → β} (hc : PolyTime c) (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun a => if c a = true then f a else g a := by
  refine ite_enc hc hf hg _ ?_ ?_ <;> intro a <;> cases h : c a <;> simp [enc]

@[fun_prop]
theorem not {f : α → Bool} (hf : PolyTime f) : PolyTime fun a => !(f a) := by
  refine ite_enc hf (const false) (const true) _ ?_ ?_ <;> intro a <;> cases h : f a <;> simp [enc]

@[fun_prop]
theorem and {f g : α → Bool} (hf : PolyTime f) (hg : PolyTime g) : PolyTime fun a => f a && g a := by
  refine ite_enc hf hg (const false) _ ?_ ?_ <;> intro a <;> cases h : f a <;> simp [enc]

@[fun_prop]
theorem or {f g : α → Bool} (hf : PolyTime f) (hg : PolyTime g) : PolyTime fun a => f a || g a := by
  refine ite_enc hf (const true) hg _ ?_ ?_ <;> intro a <;> cases h : f a <;> simp [enc]

@[fun_prop]
theorem xor {f g : α → Bool} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun a => (f a) ^^ (g a) := by
  refine ite_enc hf hg.not hg _ ?_ ?_ <;> intro a <;> cases h : f a <;> simp [enc]

/-! ### Lists and numbers -/

@[fun_prop]
theorem cons {f : α → β} {g : α → List β} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun a => f a :: g a := by
  obtain ⟨p, P, hp⟩ := pair hf hg
  exact ⟨p, P, hp⟩

@[fun_prop]
theorem tail {f : α → List β} (hf : PolyTime f) : PolyTime fun a => (f a).tail := by
  have : PolyTime fun l : List β => l.tail :=
    ⟨.tl, X, fun a => ⟨(enc a).size, by cases a <;> exact .tl _, by simp [sz]⟩⟩
  exact this.comp hf

/-- `true` iff the list is empty. -/
@[fun_prop]
theorem isEmpty {f : α → List β} (hf : PolyTime f) : PolyTime fun a => (f a).isEmpty := by
  refine ite_enc hf (const false) (const true) _ ?_ ?_ <;> intro a <;> cases h : f a <;>
    simp [enc, encList]

@[fun_prop]
theorem headD {f : α → List β} {g : α → β} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun a => (f a).headD (g a) := by
  have h1 : PolyTime fun a => (enc (f a)).hd := by
    obtain ⟨p, P, hp⟩ := hf
    refine ⟨.comp .hd p, P + P + 1, fun a => ?_⟩
    obtain ⟨t, h3, h4⟩ := hp a
    exact ⟨_, .comp h3 (.hd _), by have := h3.size_le; simp; omega⟩
  have h2 : PolyTime fun a => enc (g a) := by
    obtain ⟨p, P, hp⟩ := hg
    exact ⟨p, P, hp⟩
  have h3 : PolyTime fun a => enc ((f a).headD (g a)) := by
    refine ite_enc hf h1 h2 _ ?_ ?_ <;> intro a <;> cases h : f a <;> simp [enc, encList, Data.hd]
  obtain ⟨p, P, hp⟩ := h3
  exact ⟨p, P, hp⟩

@[fun_prop]
theorem succ {f : α → ℕ} (hf : PolyTime f) : PolyTime fun a => f a + 1 := by
  obtain ⟨p, P, hp⟩ := pair (const (α := α) ()) hf
  exact ⟨p, P, hp⟩

@[fun_prop]
theorem sumInl {f : α → β} (hf : PolyTime f) : PolyTime fun a => (Sum.inl (f a) : β ⊕ γ) := by
  obtain ⟨p, P, hp⟩ := pair (const (α := α) ()) hf
  exact ⟨p, P, hp⟩

@[fun_prop]
theorem sumInr {f : α → γ} (hf : PolyTime f) : PolyTime fun a => (Sum.inr (f a) : β ⊕ γ) := by
  obtain ⟨p, P, hp⟩ := pair (const (α := α) true) hf
  exact ⟨p, P, hp⟩

@[fun_prop]
theorem pred {f : α → ℕ} (hf : PolyTime f) : PolyTime fun a => f a - 1 := by
  have : PolyTime fun n : ℕ => n - 1 :=
    ⟨.tl, X, fun a => ⟨(enc a).size, by cases a <;> exact .tl _, by simp [sz]⟩⟩
  exact this.comp hf

@[fun_prop]
theorem eqZero {f : α → ℕ} (hf : PolyTime f) : PolyTime fun a => f a == 0 := by
  refine ite_enc hf (const false) (const true) _ ?_ ?_ <;> intro a <;> cases h : f a <;>
    simp [enc, encNat]

/-- Case distinction on the kind of a sum. -/
theorem sumElim {f : α → β ⊕ γ} {g : α → β → δ} {h : α → γ → δ} (hf : PolyTime f)
    (hg : PolyTime fun p : α × β => g p.1 p.2) (hh : PolyTime fun p : α × γ => h p.1 p.2) :
    PolyTime fun a => (f a).elim (g a) (h a) := by
  -- the encoded value of the sum, and the encoded result of the two branches on trees
  obtain ⟨pf, F, hF⟩ := hf
  obtain ⟨pg, G, hG⟩ := hg
  obtain ⟨ph, H, hH⟩ := hh
  -- input: the pair of `f a` and `a`
  let arg : Prog := .cons .tl (.comp .tl .hd)
  refine ⟨.comp (.ite (.comp .hd .hd) (.comp ph arg) (.comp pg arg)) (.cons pf .id),
    (F + X + 1) + (6 * (F + X + 1) + 10 + G.comp (F + X + 1) + H.comp (F + X + 1)) + 1, fun a => ?_⟩
  obtain ⟨s, h1, h2⟩ := hF a
  have e1 := h1.size_le
  have hx : Run (.cons pf .id) (enc a) (.cons (enc (f a)) (enc a)) (s + (enc a).size + 1) :=
    .cons h1 (.id _)
  cases hfa : f a with
  | inl b =>
    rw [hfa] at hx e1
    obtain ⟨t, h3, h4⟩ := hG (a, b)
    have ha : Run arg (.cons (enc (Sum.inl b : β ⊕ γ)) (enc a)) (enc (a, b)) _ :=
      .cons (.tl _) (.comp (.hd _) (.tl _))
    refine ⟨_, .comp hx (.iteF (.comp (.hd _) (.hd _)) (.comp ha (by simpa [hfa] using h3))), ?_⟩
    have h5 := h4.trans (eval_mono G (b := (F + X + 1 : ℕ[X]).eval (sz a)) (by
      have : (enc (Sum.inl b : β ⊕ γ)).size = 1 + sz b + 1 := rfl
      have h9 : sz (a, b) = sz a + sz b + 1 := sz_prod _ _
      rw [h9]; simp only [sz, eval_add, eval_X, eval_one] at *; omega))
    simp only [Data.size, eval_add, eval_X, eval_one, eval_mul, eval_comp, Data.hd, eval_ofNat] at *
    simp only [sz] at *
    omega
  | inr b =>
    rw [hfa] at hx e1
    obtain ⟨t, h3, h4⟩ := hH (a, b)
    have ha : Run arg (.cons (enc (Sum.inr b : β ⊕ γ)) (enc a)) (enc (a, b)) _ :=
      .cons (.tl _) (.comp (.hd _) (.tl _))
    refine ⟨_, .comp hx (.iteT (.comp (.hd _) (.hd _)) (.comp ha (by simpa [hfa] using h3))), ?_⟩
    have h5 := h4.trans (eval_mono H (b := (F + X + 1 : ℕ[X]).eval (sz a)) (by
      have : (enc (Sum.inr b : β ⊕ γ)).size = 3 + sz b + 1 := rfl
      have h9 : sz (a, b) = sz a + sz b + 1 := sz_prod _ _
      rw [h9]; simp only [sz, eval_add, eval_X, eval_one] at *; omega))
    simp only [Data.size, eval_add, eval_X, eval_one, eval_mul, eval_comp, Data.hd, eval_ofNat] at *
    simp only [sz] at *
    omega

/-! ### Loops -/

/-- A loop that runs until the list in the first component of the state is empty. -/
theorem while_ {init : α → List β × γ} {step : List β × γ → List β × γ} {res : α → γ}
    (hi : PolyTime init) (hs : PolyTime step) {T S : α → ℕ} (hT : PolySize T) (hS : PolySize S)
    (hrun : ∀ a, ∃ k ≤ T a, step^[k] (init a) = ([], res a) ∧
      (∀ j < k, (step^[j] (init a)).1 ≠ []) ∧ ∀ j ≤ k, sz (step^[j] (init a)) ≤ S a) :
    PolyTime res := by
  obtain ⟨q, Q, hq⟩ := hs
  have hloop : PolyTime fun a => (([], res a) : List β × γ) := by
    obtain ⟨p, P, hp⟩ := hi
    obtain ⟨R, hR⟩ := ((PolySize.poly P (PolySize.size (α := α))).add
      ((hT.mul ((PolySize.poly Q hS).add (PolySize.const 1))).add hS)).add (PolySize.const 1)
    refine ⟨.comp (.loop q) p, R, fun a => ?_⟩
    obtain ⟨k, hk, hend, hne, hsz⟩ := hrun a
    obtain ⟨s, h1, h2⟩ := hp a
    have key : ∀ m ≤ k, ∃ t, Run (.loop q) (enc (step^[k - m] (init a)))
        (enc (([], res a) : List β × γ)) t ∧ t ≤ m * (Q.eval (S a) + 1) + S a := by
      intro m
      induction m with
      | zero =>
        intro _
        rw [Nat.sub_zero, hend]
        refine ⟨_, .stop rfl, ?_⟩
        have := hsz k le_rfl
        rw [hend] at this
        simpa [sz] using this
      | succ m ih =>
        intro hm
        obtain ⟨t, h3, h4⟩ := ih (by omega)
        obtain ⟨u, h5, h6⟩ := hq (step^[k - (m + 1)] (init a))
        have e : step (step^[k - (m + 1)] (init a)) = step^[k - m] (init a) := by
          rw [← Function.iterate_succ_apply' step]; congr 1; omega
        rw [e] at h5
        have hn := hne (k - (m + 1)) (by omega)
        refine ⟨_, .step ?_ h5 h3, ?_⟩
        · rcases hx : step^[k - (m + 1)] (init a) with ⟨l, c⟩
          rw [hx] at hn
          cases l with
          | nil => exact absurd rfl hn
          | cons b l => simp [enc, encList, Data.hd]
        · have h7 := h6.trans (eval_mono Q (hsz (k - (m + 1)) (by omega)))
          simp only at h7
          nlinarith
    obtain ⟨t, h3, h4⟩ := key k le_rfl
    rw [Nat.sub_self] at h3
    refine ⟨_, .comp h1 h3, ?_⟩
    have hRa := hR a
    simp only at hRa
    have := Nat.mul_le_mul_right (Q.eval (S a) + 1) hk
    omega
  exact hloop.snd

/-- A left fold whose intermediate results have polynomial size. -/
theorem foldl {f : α → List β} {g : α → γ} {h : α → γ → β → γ} (hf : PolyTime f) (hg : PolyTime g)
    (hh : PolyTime fun p : β × (α × γ) => h p.2.1 p.2.2 p.1) {S : α → ℕ} (hS : PolySize S)
    (hb : ∀ a l, l <+: f a → sz (l.foldl (h a) (g a)) ≤ S a) :
    PolyTime fun a => (f a).foldl (h a) (g a) := by
  by_cases hβ : Nonempty β
  · obtain ⟨b₀⟩ := hβ
    let step : List β × (α × γ) → List β × (α × γ) := fun s =>
      bif s.1.isEmpty then s else (s.1.tail, (s.2.1, h s.2.1 s.2.2 (s.1.headD b₀)))
    have hstep : PolyTime step := by
      have h1 : PolyTime fun s : List β × (α × γ) => h s.2.1 s.2.2 (s.1.headD b₀) :=
        hh.comp (g := fun p : β × (α × γ) => h p.2.1 p.2.2 p.1)
          (f := fun s : List β × (α × γ) => (s.1.headD b₀, s.2)) (by fun_prop)
      exact cond (by fun_prop) (by fun_prop) (pair (by fun_prop) (pair (by fun_prop) h1))
    have hiter : ∀ a, ∀ j ≤ (f a).length, step^[j] (f a, (a, g a)) =
        ((f a).drop j, (a, ((f a).take j).foldl (h a) (g a))) := by
      intro a j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have hj' : j < (f a).length := hj
        rw [Function.iterate_succ_apply', ih (by omega), List.drop_eq_getElem_cons hj',
          List.take_succ_eq_append_getElem hj', List.foldl_append]
        simp [step, hj', Nat.not_le.2 hj']
    refine snd (f := fun a => (a, (f a).foldl (h a) (g a))) (while_ (step := step)
      (init := fun a => (f a, (a, g a))) (by fun_prop) hstep (T := fun a => sz (f a))
      (S := fun a => sz (f a) + sz a + S a + 2) hf.size
      (((hf.size.add PolySize.size).add hS).add (PolySize.const 2)) ?_)
    intro a
    refine ⟨(f a).length, (length_lt_sz _).le, ?_, ?_, ?_⟩
    · rw [hiter a _ le_rfl]; simp
    · intro j hj
      rw [hiter a j hj.le]
      simpa using hj
    · intro j hj
      rw [hiter a j hj]
      have h1 := hb a _ (List.take_prefix j (f a))
      have h2 := sz_le_of_sublist (List.drop_sublist j (f a))
      simp only [sz_prod]
      omega
  · have : ∀ a, f a = [] := fun a => by
      cases h : f a with
      | nil => rfl
      | cons b l => exact absurd ⟨b⟩ hβ
    simpa [this] using hg

theorem reverse' : PolyTime fun l : List β => l.reverse := by
  have := foldl (α := List β) (f := fun l => l) (g := fun _ => ([] : List β))
    (h := fun _ s b => b :: s) (by fun_prop) (by fun_prop) (by fun_prop) (PolySize.size)
    (by
      intro a l hl
      have : l.foldl (fun s b => b :: s) [] = l.reverse := by simp
      rw [this, sz_reverse]
      exact sz_le_of_sublist hl.sublist)
  simpa using this

@[fun_prop]
theorem reverse {f : α → List β} (hf : PolyTime f) : PolyTime fun a => (f a).reverse :=
  reverse'.comp hf

/-- A right fold whose intermediate results have polynomial size. -/
theorem foldr {f : α → List β} {g : α → γ} {h : α → β → γ → γ} (hf : PolyTime f) (hg : PolyTime g)
    (hh : PolyTime fun p : β × (α × γ) => h p.2.1 p.1 p.2.2) {S : α → ℕ} (hS : PolySize S)
    (hb : ∀ a l, l <:+ f a → sz (l.foldr (h a) (g a)) ≤ S a) :
    PolyTime fun a => (f a).foldr (h a) (g a) := by
  have := foldl (f := fun a => (f a).reverse) (g := g) (h := fun a s b => h a b s)
    (by fun_prop) hg hh hS (by
      intro a l hl
      have h1 : l.reverse <:+ f a := by rwa [← List.reverse_prefix, List.reverse_reverse]
      have h2 := hb a _ h1
      rwa [List.foldr_reverse] at h2)
  simpa [List.foldl_reverse] using this

@[fun_prop]
theorem append {f g : α → List β} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun a => f a ++ g a := by
  have := foldr (f := f) (g := g) (h := fun _ b s => b :: s) hf hg (by fun_prop)
    (hf.size.add hg.size) (by
      intro a l hl
      have h1 := sz_le_of_sublist hl.sublist
      have h2 := sz_append l (g a)
      have h3 : l.foldr (fun b s => b :: s) (g a) = l ++ g a := by simp
      rw [h3]; omega)
  simpa using this

/-- Results for the elements of a list are uniformly small. -/
theorem elem_bound {f : α → List β} {g : α → β → γ} (hf : PolyTime f)
    (hg : PolyTime fun p : α × β => g p.1 p.2) :
    ∃ M : α → ℕ, PolySize M ∧ ∀ a, ∀ b ∈ f a, sz (g a b) ≤ M a := by
  obtain ⟨P, hP⟩ := hg.size
  refine ⟨fun a => P.eval (sz a + sz (f a) + 1),
    PolySize.poly P ((PolySize.size.add hf.size).add (PolySize.const 1)), fun a b hb => ?_⟩
  refine (hP (a, b)).trans (eval_mono P ?_)
  have := sz_le_of_mem hb
  simp only [sz_prod]; omega

@[fun_prop]
theorem map {f : α → List β} {g : α → β → γ} (hf : PolyTime f)
    (hg : PolyTime fun p : α × β => g p.1 p.2) : PolyTime fun a => (f a).map (g a) := by
  obtain ⟨M, hM, hb⟩ := elem_bound hf hg
  have h1 : PolyTime fun p : β × (α × List γ) => g p.2.1 p.1 :=
    hg.comp (g := fun p : α × β => g p.1 p.2) (f := fun p : β × (α × List γ) => (p.2.1, p.1))
      (by fun_prop)
  have := foldr (f := f) (g := fun _ => ([] : List γ)) (h := fun a b s => g a b :: s) hf
    (by fun_prop) (cons h1 (by fun_prop))
    ((hf.size.mul (hM.add (PolySize.const 1))).add (PolySize.const 1)) (by
      intro a l hl
      have h3 : l.foldr (fun b s => g a b :: s) [] = l.map (g a) := by
        induction l with
        | nil => rfl
        | cons b l ih => simp [ih ((List.suffix_cons b l).trans hl)]
      rw [h3]
      refine (sz_list_le _ (M a) ?_).trans ?_
      · intro c hc
        obtain ⟨b, hbl, rfl⟩ := List.mem_map.1 hc
        exact hb a b (hl.subset hbl)
      · have h4 := (hl.length_le).trans (length_lt_sz (f a)).le
        rw [List.length_map]
        exact Nat.add_le_add_right (Nat.mul_le_mul_right _ h4) 1)
  have e : (fun a => (f a).map (g a)) = fun a => (f a).foldr (fun b s => g a b :: s) [] := by
    funext a
    induction f a with
    | nil => rfl
    | cons b l ih => rw [List.map_cons, List.foldr_cons, ← ih]
  rw [e]; exact this

theorem sz_flatMap_le {β γ : Type} [Enc β] [Enc γ] (l : List β) (g : β → List γ) (n : ℕ)
    (h : ∀ b ∈ l, sz (g b) ≤ n) : sz (l.flatMap g) ≤ l.length * n + 1 := by
  induction l with
  | nil => simp
  | cons b l ih =>
    have h1 := h b (by simp)
    have h2 := ih fun c hc => h c (by simp [hc])
    have h3 := sz_append (g b) (l.flatMap g)
    simp only [List.flatMap_cons, List.length_cons]
    nlinarith

@[fun_prop]
theorem flatMap {f : α → List β} {g : α → β → List γ} (hf : PolyTime f)
    (hg : PolyTime fun p : α × β => g p.1 p.2) : PolyTime fun a => (f a).flatMap (g a) := by
  obtain ⟨M, hM, hb⟩ := elem_bound hf hg
  have h1 : PolyTime fun p : β × (α × List γ) => g p.2.1 p.1 :=
    hg.comp (g := fun p : α × β => g p.1 p.2) (f := fun p : β × (α × List γ) => (p.2.1, p.1))
      (by fun_prop)
  have e : ∀ a (l : List β), l.foldr (fun b s => g a b ++ s) [] = l.flatMap (g a) := by
    intro a l
    induction l with
    | nil => rfl
    | cons b l ih => simp [ih]
  have := foldr (f := f) (g := fun _ => ([] : List γ)) (h := fun a b s => g a b ++ s) hf
    (by fun_prop) (append h1 (by fun_prop))
    ((hf.size.mul hM).add (PolySize.const 1)) (by
      intro a l hl
      rw [e]
      refine (sz_flatMap_le l (g a) (M a) fun b hbl => hb a b (hl.subset hbl)).trans ?_
      have h4 := (hl.length_le).trans (length_lt_sz (f a)).le
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ h4) 1)
  simpa only [e] using this

@[fun_prop]
theorem filter {f : α → List β} {g : α → β → Bool} (hf : PolyTime f)
    (hg : PolyTime fun p : α × β => g p.1 p.2) : PolyTime fun a => (f a).filter (g a) := by
  have h := flatMap (g := fun a b => bif g a b then [b] else []) hf (cond hg (by fun_prop) (by fun_prop))
  have e : ∀ a (l : List β), l.flatMap (fun b => bif g a b then [b] else []) = l.filter (g a) := by
    intro a l
    induction l with
    | nil => rfl
    | cons b l ih => rw [List.flatMap_cons, ih, List.filter_cons]; cases g a b <;> simp
  simpa only [e] using h

@[fun_prop]
theorem any {f : α → List β} {g : α → β → Bool} (hf : PolyTime f)
    (hg : PolyTime fun p : α × β => g p.1 p.2) : PolyTime fun a => (f a).any (g a) := by
  have h := not (isEmpty (filter hf hg))
  have e : ∀ a (l : List β), (!(l.filter (g a)).isEmpty) = l.any (g a) := by
    intro a l
    induction l with
    | nil => rfl
    | cons b l ih => cases h : g a b <;> simp_all
  simpa only [e] using h

@[fun_prop]
theorem all {f : α → List β} {g : α → β → Bool} (hf : PolyTime f)
    (hg : PolyTime fun p : α × β => g p.1 p.2) : PolyTime fun a => (f a).all (g a) := by
  have h := not (any hf (g := fun a b => !(g a b)) (not hg))
  simpa [List.not_any_eq_all_not] using h

@[fun_prop]
theorem length {f : α → List β} (hf : PolyTime f) : PolyTime fun a => (f a).length := by
  have e : ∀ l : List β, l.foldr (fun _ s => s + 1) 0 = l.length := by
    intro l; induction l with
    | nil => rfl
    | cons b l ih => simp [ih]
  have := foldr (f := f) (g := fun _ => 0) (h := fun _ _ s => s + 1) hf (by fun_prop) (by fun_prop)
    ((PolySize.const 2).mul hf.size) (by
      intro a l hl
      have h4 := hl.length_le
      have := length_lt_sz (f a)
      rw [e, sz_nat]; omega)
  simpa only [e] using this

/-- Bounded iteration. -/
theorem iterate {f : α → ℕ} {g : α → γ} {h : α → γ → γ} (hf : PolyTime f) (hg : PolyTime g)
    (hh : PolyTime fun p : α × γ => h p.1 p.2) {S : α → ℕ} (hS : PolySize S)
    (hb : ∀ a, ∀ j ≤ f a, sz ((h a)^[j] (g a)) ≤ S a) :
    PolyTime fun a => (h a)^[f a] (g a) := by
  have h0 : PolyTime fun a => List.replicate (f a) () := by
    refine of_enc hf (fun a => a) (fun _ => rfl) fun a => ?_
    induction f a with
    | zero => rfl
    | succ n ih =>
      have : enc (n + 1) = .cons .nil (enc n) := rfl
      rw [this, ih]; rfl
  have e : ∀ a (l : List Unit), l.foldl (fun s _ => h a s) (g a) = (h a)^[l.length] (g a) := by
    intro a l
    induction l using List.reverseRecOn with
    | nil => rfl
    | append_singleton l b ih =>
      rw [List.foldl_append, ih, List.length_append, List.length_singleton,
        Function.iterate_succ_apply']
      rfl
  have := foldl (h := fun a s (_ : Unit) => h a s) h0 hg
    (hh.comp (g := fun p : α × γ => h p.1 p.2) (f := fun p : Unit × (α × γ) => p.2) (by fun_prop)) hS
    (by
      intro a l hl
      rw [e]
      exact hb a _ (by simpa using hl.length_le))
  simpa only [e, List.length_replicate] using this

@[fun_prop]
theorem range {f : α → ℕ} (hf : PolyTime f) : PolyTime fun a => List.range (f a) := by
  have e : ∀ n, (fun s : ℕ × List ℕ => (s.1 + 1, s.1 :: s.2))^[n] (0, []) =
      (n, (List.range n).reverse) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, List.range_succ]; simp
  have := iterate (f := f) (g := fun _ => ((0, []) : ℕ × List ℕ))
    (h := fun _ s => (s.1 + 1, s.1 :: s.2)) hf (by fun_prop) (by fun_prop)
    (S := fun a => 2 * sz (f a) + sz (f a) * (sz (f a) + 1) + 3)
    ((((PolySize.const 2).mul hf.size).add (hf.size.mul (hf.size.add (PolySize.const 1)))).add
      (PolySize.const 3)) (by
      intro a j hj
      rw [e]
      have h1 : sz (List.range j) ≤ j * (2 * j + 1) + 1 := by
        have := sz_list_le (List.range j) (2 * j) (by
          intro b hb
          have := List.mem_range.1 hb
          rw [sz_nat]; omega)
        simpa using this
      have h2 : j * (2 * j + 1) ≤ sz (f a) * (sz (f a) + 1) := by
        rw [sz_nat]; exact Nat.mul_le_mul (by omega) (by omega)
      rw [sz_prod, sz_reverse, sz_nat]
      simp only [sz_nat] at *
      omega)
  have h2 := reverse (snd this)
  simpa only [e, List.reverse_reverse] using h2

@[fun_prop]
theorem add {f g : α → ℕ} (hf : PolyTime f) (hg : PolyTime g) : PolyTime fun a => f a + g a := by
  have := length (append (range hf) (range hg))
  simpa using this

@[fun_prop]
theorem mul {f g : α → ℕ} (hf : PolyTime f) (hg : PolyTime g) : PolyTime fun a => f a * g a := by
  have := length (flatMap (g := fun a _ => List.range (g a)) (range hf)
    (range (hg.comp (f := fun p : α × ℕ => p.1) (by fun_prop))))
  simpa [List.length_flatMap] using this

@[fun_prop]
theorem sub {f g : α → ℕ} (hf : PolyTime f) (hg : PolyTime g) : PolyTime fun a => f a - g a := by
  have e : ∀ n m : ℕ, (fun s => s - 1)^[n] m = m - n := by
    intro n m
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih]; omega
  have := iterate (f := g) (g := f) (h := fun _ s => s - 1) hg hf (by fun_prop) hf.size (by
    intro a j _; rw [e]; simp only [sz_nat]; omega)
  simpa only [e] using this

@[fun_prop]
theorem natEq {f g : α → ℕ} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun a => decide (f a = g a) := by
  have := and (eqZero (sub hf hg)) (eqZero (sub hg hf))
  convert this using 2 with a
  rw [Bool.eq_iff_iff]; simp; omega

@[fun_prop]
theorem natLt {f g : α → ℕ} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun a => decide (f a < g a) := by
  have := eqZero (sub (succ hf) hg)
  convert this using 2 with a
  rw [Bool.eq_iff_iff]; simp; omega

@[fun_prop]
theorem drop {f : α → List β} {g : α → ℕ} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun a => (f a).drop (g a) := by
  have e : ∀ n (l : List β), List.tail^[n] l = l.drop n := by
    intro n l
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, List.tail_drop]
  have := iterate (f := g) (g := f) (h := fun _ s => s.tail) hg hf (by fun_prop) hf.size (by
    intro a j _
    have : (fun s : List β => s.tail)^[j] (f a) = (f a).drop j := e j (f a)
    rw [this]; exact sz_le_of_sublist (List.drop_sublist _ _))
  have h2 : (fun a => (f a).drop (g a)) = fun a => (fun s : List β => s.tail)^[g a] (f a) :=
    funext fun a => (e _ _).symm
  rw [h2]; exact this

@[fun_prop]
theorem getD {f : α → List β} {g : α → ℕ} {d : α → β} (hf : PolyTime f) (hg : PolyTime g)
    (hd : PolyTime d) : PolyTime fun a => (f a).getD (g a) (d a) := by
  have := headD (drop hf hg) hd
  convert this using 2 with a
  rw [List.headD_eq_head?_getD, List.head?_drop, List.getD_eq_getElem?_getD]

@[fun_prop]
theorem getLastD {f : α → List β} {d : α → β} (hf : PolyTime f) (hd : PolyTime d) :
    PolyTime fun a => (f a).getLastD (d a) := by
  have := headD (reverse hf) hd
  convert this using 2 with a
  rw [List.headD_eq_head?_getD, List.head?_reverse, List.getLastD_eq_getLast?]

@[fun_prop]
theorem replicate {f : α → ℕ} {g : α → β} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun a => List.replicate (f a) (g a) := by
  have := map (g := fun a _ => g a) (range hf) (hg.comp (f := fun p : α × ℕ => p.1) (by fun_prop))
  simpa [List.map_const'] using this

@[fun_prop]
theorem containsNat {f : α → List ℕ} {g : α → ℕ} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun a => decide (g a ∈ f a) := by
  have := any (g := fun a b => decide (g a = b)) hf
    (natEq (hg.comp (f := fun p : α × ℕ => p.1) (by fun_prop)) (by fun_prop))
  convert this using 2 with a
  rw [Bool.eq_iff_iff]; simp

theorem polyEval (P : ℕ[X]) {f : α → ℕ} (hf : PolyTime f) : PolyTime fun a => P.eval (f a) := by
  induction P using Polynomial.induction_on with
  | C n => simpa using const n
  | add P Q hP hQ => simpa using add hP hQ
  | monomial n c h =>
    have := mul h hf
    simpa [pow_succ, mul_assoc] using this

end PolyTime

end Staleness
