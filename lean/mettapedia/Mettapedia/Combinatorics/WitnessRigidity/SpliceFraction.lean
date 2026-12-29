import Mettapedia.Combinatorics.WitnessRigidity.SpliceEnvelope

/-!
# Fractional covers and the value of invariant upper certificates
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SpliceMasks
open Finset
open scoped Classical BigOperators

noncomputable section

variable {I C Z J : Type*} [Fintype I] [Fintype C] [Fintype Z] [Fintype J]
variable {P A U : (I → C) → (I → Z) → ℚ}

structure Fractional (P : (I → C) → (I → Z) → ℚ) : Prop where
  nonneg : ∀ c x, 0 ≤ P c x
  covers : ∀ p : I → C → Z, ∑ c, P c (fun i => p i (c i)) = 1

def cost (P : (I → C) → (I → Z) → ℚ) : ((I → C) → (I → Z) → ℚ) →+ ℚ where
  toFun A := ∑ c, ∑ x, P c x * A c x
  map_zero' := by simp
  map_add' _ _ := by simp [mul_add,sum_add_distrib]

theorem Fractional.response (h : Fractional P) (p : I → C → Z) (t : ℚ) :
    cost P (SpliceMasks.response p t) = t := by
  simp only [cost,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
  have he (c : I → C) :
      ∑ x, P c x * SpliceMasks.response p t c x = P c (fun i => p i (c i)) * t := by
    unfold SpliceMasks.response
    rw [sum_eq_single (fun i => p i (c i))]
    · simp
    · intro x _ hx
      rw [ite_eq_right (fun h => hx (funext fun i => (h i).symm)),mul_zero]
    simp
  simp_rw [he]
  rw [← sum_mul,h.covers,one_mul]

theorem Fractional.mono (h : Fractional P) (ha : ∀ c x, A c x ≤ U c x) :
    cost P A ≤ cost P U :=
  sum_le_sum fun c _ => sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (ha c x) (h.nonneg c x)

variable [Nonempty C] [Nonempty Z]

theorem Fractional.exact (h : Fractional P) (hu : NoSignal U) (c : I → C) :
    cost P U = ∑ x, U c x := by
  have ht := hu.test (cost P) (contract (fun _ => c)) (by
    intro p t
    rw [h.response,(const_separated c).resolves.response])
  exact ht

theorem Fractional.bound (h : Fractional P) (hu : NoSignal U)
    (ha : ∀ c x, A c x ≤ U c x) (c : I → C) :
    cost P A ≤ ∑ x, U c x :=
  (h.mono ha).trans_eq (h.exact hu c)

end

end Mettapedia.Combinatorics.WitnessRigidity.SpliceMasks
