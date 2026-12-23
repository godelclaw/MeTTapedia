import Mathlib.Algebra.Group.Pointwise.Set.Scalar
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Order.Preorder.Finite

/-!
# Reversible histories with a choice of acceptable answers

Letters act on a state by a group action. The implementation is an
arbitrary deterministic machine reading the letters in order. It may
forget information irreversibly and may reach different memory states
for different histories leading to the same actual state.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Reversible
open scoped Pointwise

variable {G X A W M : Type*}

structure Machine (A W M : Type*) where
  start : M
  update : M → A → M
  answer : M → W

namespace Machine

variable (K : Machine A W M)

def walk (u : M) (l : List A) := l.foldl K.update u

theorem walk_append (u : M) (l r : List A) :
    K.walk u (l ++ r) = K.walk (K.walk u l) r := by
  simp [walk]

end Machine

variable [Group G] [MulAction G X] (letter : A → G)

/-- The first event acts first, so later factors are on the left. -/
def product : List A → G
  | [] => 1
  | a::w => product w * letter a

theorem product_append (l r : List A) :
    product letter (l ++ r) = product letter r * product letter l := by
  induction l with
  | nil => simp [product]
  | cons a l ih => simp only [List.cons_append,product,ih,mul_assoc]

def generates := Function.Surjective (product letter)

variable (x : X) (good : X → W → Prop) (K : Machine A W M)

def correct :=
  ∀ l, good (product letter l • x) (K.answer (K.walk K.start l))

def support (u : M) : Set X :=
  {y | ∃ l, K.walk K.start l = u ∧ product letter l • x = y}

theorem start_mem : x ∈ support letter x K K.start :=
  ⟨[],rfl,one_smul _ _⟩

theorem compatible (ok : correct letter x good K) (u : M) :
    ∀ y ∈ support letter x K u, good y (K.answer u) := by
  rintro _ ⟨l,rfl,rfl⟩
  exact ok l

theorem advance (u : M) (l : List A) :
    product letter l • support letter x K u ⊆ support letter x K (K.walk u l) := by
  rintro _ ⟨_,⟨r,rfl,rfl⟩,rfl⟩
  exact ⟨r ++ l,K.walk_append ..,by rw [product_append,mul_smul]⟩

theorem translate (gen : generates letter) (u : M) (g : G) :
    ∃ v, g • support letter x K u ⊆ support letter x K v := by
  obtain ⟨l,rfl⟩ := gen g
  exact ⟨_,advance ..⟩

end Mettapedia.Combinatorics.WitnessRigidity.Reversible
