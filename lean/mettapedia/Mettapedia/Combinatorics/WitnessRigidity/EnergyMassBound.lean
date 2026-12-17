import Mettapedia.Combinatorics.WitnessRigidity.EnergySite

/-!
# Energy and support of a collection of output values
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Energy

open Lift

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]

theorem on_subset (P : X → Y) (w : X → ℤ) (A : Finset Y) :
    (∑ x, if P x ∈ A then w x else 0)^2 ≤ (A.card : ℤ) * energy P w := by
  let f (y : Y) : ℤ := if y ∈ A then 1 else 0
  have g := sum_mul_sq_le_sq_mul_sq univ (mass P w) f
  rw [transfer] at g
  have e : (∑ y, (f y)^2) = A.card := by
    simp [f,ite_pow]
  rw [e,mul_comm _ (A.card : ℤ)] at g
  simpa only [energy,f,mul_ite,mul_one,mul_zero] using g

theorem single_mass (P : X → Y) (w : X → ℤ) (z : Y) :
    (mass P w z)^2 ≤ energy P w :=
  single_le_sum (f := fun y => mass P w y ^ 2) (fun _ _ => sq_nonneg _) (mem_univ z)

variable {I : Type*} [Fintype I] [DecidableEq I] [AddCommGroup Y] [Module F Y]
  {P : (I → Site) → Y}

theorem ceiling (h : Quadratic P) : energy P (weight score) ≤ 144^Fintype.card I := by
  simpa only [total] using bound h envelope

def allowed (a : I → Site) := ∀ i, good (a i)

instance (a : I → Site) : Decidable (allowed a) := by unfold allowed; infer_instance

omit [DecidableEq I] in
theorem legal_score (a : I → Site) (g : allowed a) :
    weight score a = 2^Fintype.card I := by
  simp [weight,score,show ∀ i, good (a i) from g]

theorem total_score (I : Type*) [Fintype I] [DecidableEq I] :
    (∑ a : I → Site, if allowed a then weight score a else 0) = 14^Fintype.card I := by
  let k (p : Site) : ℤ := if good p then 2 else 0
  have v : ∑ p, k p = 14 := by unfold k; decide
  rw [← v,← weight_sum]
  apply sum_congr rfl
  intro a _
  by_cases g : allowed a
  · simp [g,weight,k,score,show ∀ i, good (a i) from g]
  simp only [g,↓reduceIte]
  unfold allowed at g
  push Not at g
  obtain ⟨i,n⟩ := g
  exact (prod_eq_zero (mem_univ i) (by simp [k,n] : k (a i) = 0)).symm

end Energy
end Mettapedia.Combinatorics.WitnessRigidity
