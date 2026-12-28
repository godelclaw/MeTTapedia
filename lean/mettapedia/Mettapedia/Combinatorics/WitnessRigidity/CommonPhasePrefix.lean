import Mettapedia.Combinatorics.WitnessRigidity.CommonPhaseFamily

/-!
# Reading a dyadic prefix of the actual negation transcript
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CommonPhase
open Finset InversionBatches SharedNot GateBudget DisjunctionCost NestedCost
open scoped Classical

variable {X Y Z : Type*}

noncomputable section

variable {S T U : Pool X} {p q r f : X → Bool} {k a b s t i j n m : ℕ}
variable {F G : Pool X} {u v : X → ℕ}

variable {d l : ℕ} {x y : X} {e : Y → X}

def Same (u : X → ℕ) (d : ℕ) (e : Y → X) :=
  ∀ y z, u (e y) / 2^d = u (e z) / 2^d

def headBit (p : X → Bool) (k : ℕ) (u : X → ℕ) (x : X) :=
  u x + if p x then 2^k else 0

theorem head_eq (hu : ∀ x, u x < 2^k) (hd : d ≤ k)
    (he : headBit p k u x / 2^d = headBit p k u y / 2^d) :
    p x = p y ∧ u x / 2^d = u y / 2^d := by
  have hp : 0 < 2^d := pow_pos (by decide) _
  have small (z) : u z / 2^d < 2^(k-d) :=
    (Nat.div_lt_iff_lt_mul hp).mpr (by rw [Nat.pow_sub_mul_pow _ hd]; exact hu z)
  have plus (z) : (u z + 2^k) / 2^d = u z / 2^d + 2^(k-d) := by
    conv => lhs; lhs; rhs; rw [← Nat.pow_sub_mul_pow 2 hd]
    exact Nat.add_mul_div_right _ _ hp
  have hsx := small x
  have hsy := small y
  have hz : 0 ≤ u x / 2^d := Nat.zero_le _
  have hz' : 0 ≤ u y / 2^d := Nat.zero_le _
  cases hx : p x <;> cases hy : p y <;> simp [headBit,hx,hy,plus] at he ⊢ <;> omega

theorem drop_first (hu : ∀ x, u x < 2^k) (hd : d ≤ k)
    (h : Same (headBit p k u) d e) : ¬ Varies (p ∘ e) ∧ Same u d e := by
  constructor
  · rintro ⟨y,z,hne⟩
    exact hne (head_eq hu hd (h y z)).1
  exact fun y z => (head_eq hu hd (h y z)).2

theorem head_mono (hp : p ∈ S) (hu : ∀ x, u x < 2^k)
    (hm : ∀ ⦃x y⦄, Seen (insert (GateBudget.flip p) S) x y →
      u x ≤ u y ∧ (u x = u y → Seen T x y)) (h : Seen S x y) :
    headBit p k u x ≤ headBit p k u y ∧
      (headBit p k u x = headBit p k u y → Seen T x y) := by
  by_cases eq : p x = p y
  · have hh : Seen (insert (GateBudget.flip p) S) x y := by
      intro q hq
      rcases mem_insert.mp hq with rfl|hq
      · simp [GateBudget.flip,eq]
      exact h q hq
    obtain ⟨inc,out⟩ := hm hh
    unfold headBit
    rw [eq]
    exact ⟨Nat.add_le_add_right inc _,fun e => out (Nat.add_right_cancel e)⟩
  have hb := Bool.le_iff_imp.mp (h p hp)
  have hx : p x = false := by cases h₁ : p x <;> cases h₂ : p y <;> simp_all
  have hy : p y = true := by cases h₁ : p x <;> cases h₂ : p y <;> simp_all
  have := hu x
  have lt : headBit p k u x < headBit p k u y := by simp [headBit,hx,hy]; omega
  exact ⟨lt.le,fun h => False.elim (lt.ne h)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.CommonPhase
