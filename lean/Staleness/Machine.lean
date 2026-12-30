import Mathlib

/-!
# The machine model

Mathlib has no complexity classes with closure properties, so we define them here from scratch.

* Data are binary trees.  Every other type is encoded as a tree.
* Programs are those of a small WHILE language on trees (in the style of Jones, *Computability and
  Complexity*, 1997).  `Run p x y t` says that program `p` on input `x` stops with output `y` after `t`
  time units.
* The cost model charges for copying: every operation that yields a tree costs at least the size of this
  tree.  Hence a computation with polynomial time also needs polynomial space, and each operation can be
  carried out by a multi-tape Turing machine in time polynomial in the trees involved.
* `PolyTime`, `InP`, `InNP`, `InCoNP`, polynomial many-one reductions and completeness are defined from
  `Run` in the usual way.
-/

namespace Staleness

open Polynomial

/-- Binary trees. -/
inductive Data
  | nil : Data
  | cons (a b : Data) : Data
  deriving DecidableEq

namespace Data

/-- Number of nodes. -/
def size : Data → ℕ
  | nil => 1
  | cons a b => a.size + b.size + 1

def hd : Data → Data
  | nil => nil
  | cons a _ => a

def tl : Data → Data
  | nil => nil
  | cons _ b => b

theorem size_pos (x : Data) : 0 < x.size := by cases x <;> simp [size]

theorem size_hd (x : Data) : x.hd.size ≤ x.size := by cases x <;> simp [size, hd]; omega

theorem size_tl (x : Data) : x.tl.size ≤ x.size := by cases x <;> simp [size, tl]; omega

end Data

/-- Programs. `loop b` repeats `b` as long as the head of the current value is not `nil`. -/
inductive Prog
  | id : Prog
  | nil : Prog
  | hd : Prog
  | tl : Prog
  | cons (p q : Prog) : Prog
  | comp (p q : Prog) : Prog
  | ite (c p q : Prog) : Prog
  | loop (b : Prog) : Prog

/-- `Run p x y t`: program `p` on input `x` stops with output `y` after `t` time units. -/
inductive Run : Prog → Data → Data → ℕ → Prop
  | id (x) : Run .id x x x.size
  | nil (x) : Run .nil x .nil 1
  | hd (x) : Run .hd x x.hd x.size
  | tl (x) : Run .tl x x.tl x.size
  | cons {p q x a b s t} : Run p x a s → Run q x b t → Run (.cons p q) x (.cons a b) (s + t + 1)
  | comp {p q x y z s t} : Run q x y s → Run p y z t → Run (.comp p q) x z (s + t + 1)
  | iteT {c p q x a b y s t} : Run c x (.cons a b) s → Run p x y t → Run (.ite c p q) x y (s + t + 1)
  | iteF {c p q x y s t} : Run c x .nil s → Run q x y t → Run (.ite c p q) x y (s + t + 1)
  | stop {b x} : x.hd = .nil → Run (.loop b) x x x.size
  | step {b x y z s t} : x.hd ≠ .nil → Run b x y s → Run (.loop b) y z t →
      Run (.loop b) x z (s + t + 1)

/-- The time is at least the size of the output. -/
theorem Run.size_le {p x y t} (h : Run p x y t) : y.size ≤ t := by
  induction h with
  | hd x => exact x.size_hd
  | tl x => exact x.size_tl
  | id x => exact le_rfl
  | nil x => exact le_rfl
  | stop _ => exact le_rfl
  | cons _ _ h1 h2 => simp only [Data.size]; omega
  | comp _ _ h1 h2 => omega
  | iteT _ _ h1 h2 => omega
  | iteF _ _ h1 h2 => omega
  | step _ _ _ h1 h2 => omega

/-- Programs are deterministic: output and time are functions of the input. -/
theorem Run.det {p x y y' t t'} (h : Run p x y t) (h' : Run p x y' t') : y = y' ∧ t = t' := by
  induction h generalizing y' t' with
  | id x => cases h'; exact ⟨rfl, rfl⟩
  | nil x => cases h'; exact ⟨rfl, rfl⟩
  | hd x => cases h'; exact ⟨rfl, rfl⟩
  | tl x => cases h'; exact ⟨rfl, rfl⟩
  | cons _ _ i1 i2 =>
    cases h' with
    | cons a b => obtain ⟨rfl, rfl⟩ := i1 a; obtain ⟨rfl, rfl⟩ := i2 b; exact ⟨rfl, rfl⟩
  | comp _ _ i1 i2 =>
    cases h' with
    | comp a b => obtain ⟨rfl, rfl⟩ := i1 a; obtain ⟨rfl, rfl⟩ := i2 b; exact ⟨rfl, rfl⟩
  | iteT _ _ i1 i2 =>
    cases h' with
    | iteT a b => obtain ⟨_, rfl⟩ := i1 a; obtain ⟨rfl, rfl⟩ := i2 b; exact ⟨rfl, rfl⟩
    | iteF a b => obtain ⟨h, _⟩ := i1 a; cases h
  | iteF _ _ i1 i2 =>
    cases h' with
    | iteT a b => obtain ⟨h, _⟩ := i1 a; cases h
    | iteF a b => obtain ⟨_, rfl⟩ := i1 a; obtain ⟨rfl, rfl⟩ := i2 b; exact ⟨rfl, rfl⟩
  | stop hx =>
    cases h' with
    | stop _ => exact ⟨rfl, rfl⟩
    | step hx' _ _ => exact absurd hx hx'
  | step hx _ _ i1 i2 =>
    cases h' with
    | stop hx' => exact absurd hx' hx
    | step _ a b => obtain ⟨rfl, rfl⟩ := i1 a; obtain ⟨rfl, rfl⟩ := i2 b; exact ⟨rfl, rfl⟩

/-! ### Encodings -/

/-- A type whose elements are encoded as trees. -/
class Enc (α : Type) where
  enc : α → Data
  inj : Function.Injective enc

export Enc (enc)

instance : Enc Data := ⟨id, fun _ _ h => h⟩

instance : Enc Unit := ⟨fun _ => .nil, fun _ _ _ => rfl⟩

instance : Enc Bool :=
  ⟨fun b => if b then .cons .nil .nil else .nil, by intro a b; cases a <;> cases b <;> simp⟩

/-- Natural numbers are encoded in unary.  The paper measures sizes in atoms, and atoms, inputs and
nodes are counted.  Large numbers in the algorithms are written in binary as `List Bool`. -/
def encNat : ℕ → Data
  | 0 => .nil
  | n + 1 => .cons .nil (encNat n)

theorem encNat_inj : Function.Injective encNat := by
  intro a
  induction a with
  | zero => intro b; cases b <;> simp [encNat]
  | succ a ih =>
    intro b h
    cases b with
    | zero => simp [encNat] at h
    | succ b => simp only [encNat, Data.cons.injEq, true_and] at h; rw [ih h]

instance : Enc ℕ := ⟨encNat, encNat_inj⟩

instance {α β : Type} [Enc α] [Enc β] : Enc (α × β) :=
  ⟨fun p => .cons (enc p.1) (enc p.2), by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [Data.cons.injEq] at h
    rw [Enc.inj h.1, Enc.inj h.2]⟩

def encSum {α β : Type} [Enc α] [Enc β] : α ⊕ β → Data
  | .inl a => .cons .nil (enc a)
  | .inr b => .cons (.cons .nil .nil) (enc b)

instance {α β : Type} [Enc α] [Enc β] : Enc (α ⊕ β) :=
  ⟨encSum, by
    rintro (a | a) (b | b) h <;> simp only [encSum, Data.cons.injEq, reduceCtorEq, false_and,
      true_and] at h
    · rw [Enc.inj h]
    · rw [Enc.inj h]⟩

def encList {α : Type} [Enc α] : List α → Data
  | [] => .nil
  | a :: l => .cons (enc a) (encList l)

theorem encList_inj {α : Type} [Enc α] : Function.Injective (encList (α := α)) := by
  intro a
  induction a with
  | nil => intro b; cases b <;> simp [encList]
  | cons x l ih =>
    intro b h
    cases b with
    | nil => simp [encList] at h
    | cons y m =>
      simp only [encList, Data.cons.injEq] at h
      rw [Enc.inj h.1, ih h.2]

instance {α : Type} [Enc α] : Enc (List α) := ⟨encList, encList_inj⟩

/-- The size of an input. -/
def sz {α : Type} [Enc α] (a : α) : ℕ := (enc a).size

/-! ### Complexity classes -/

/-- `f` can be computed in polynomial time. -/
@[fun_prop]
def PolyTime {α β : Type} [Enc α] [Enc β] (f : α → β) : Prop :=
  ∃ (p : Prog) (P : ℕ[X]), ∀ a, ∃ t, Run p (enc a) (enc (f a)) t ∧ t ≤ P.eval (sz a)

/-- Decision problems in P. -/
def InP {α : Type} [Enc α] (L : α → Prop) : Prop :=
  ∃ f : α → Bool, PolyTime f ∧ ∀ a, L a ↔ f a = true

/-- Decision problems in NP: yes-instances have a certificate of polynomial length that can be checked
in polynomial time. -/
def InNP {α : Type} [Enc α] (L : α → Prop) : Prop :=
  ∃ (V : α × List Bool → Bool) (P : ℕ[X]), PolyTime V ∧
    ∀ a, L a ↔ ∃ w : List Bool, w.length ≤ P.eval (sz a) ∧ V (a, w) = true

/-- Decision problems in coNP. -/
def InCoNP {α : Type} [Enc α] (L : α → Prop) : Prop := InNP fun a => ¬ L a

/-- Polynomial-time many-one reductions. -/
def Reduces {α β : Type} [Enc α] [Enc β] (L : α → Prop) (M : β → Prop) : Prop :=
  ∃ f : α → β, PolyTime f ∧ ∀ a, L a ↔ M (f a)

/-- Every problem in coNP reduces to `M`. -/
def CoNPHard {β : Type} [Enc β] (M : β → Prop) : Prop :=
  ∀ (α : Type) [Enc α] (L : α → Prop), InCoNP L → Reduces L M

/-- coNP-complete problems. -/
def CoNPComplete {β : Type} [Enc β] (M : β → Prop) : Prop := InCoNP M ∧ CoNPHard M

end Staleness
