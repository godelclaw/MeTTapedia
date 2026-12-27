import Mettapedia.Combinatorics.WitnessRigidity.PermutationCutsPermanent

/-!
# Glynn signs over the integers before division
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PermutationCuts
open Finset CutChain
open scoped Classical

variable {K I T : Type*} [Field K] [Fintype I] [DecidableEq I] [Fintype T]

noncomputable section

open IntegralPermanent

def value (x : I → I) (s : Finset I) : ℤ :=
  (∏ i, if i ∈ s then (1:ℤ) else -1) * ∏ i, if x i ∈ s then (1:ℤ) else -1

variable {n : ℕ}

theorem glynn_full (x : Fin n → Fin n) :
    ∑ S : Finset (Fin n), value x S = if Function.Bijective x then (2:ℤ)^n else 0 := by
  by_cases e : Function.Bijective x
  · have one (S : Finset (Fin n)) : value x S = 1 := by
      have u : ∏ i, sign S (x i) = ∏ i, sign S i := Equiv.prod_comp (Equiv.ofBijective x e) _
      change (∏ i, sign S i) * (∏ i, sign S (x i)) = 1
      rw [u,← prod_mul_distrib]
      exact prod_eq_one fun i _ => by by_cases h : i ∈ S <;> simp [sign,h]
    rw [ite_eq_left e]
    simp [one,Fintype.card_finset]
  rw [ite_eq_right e]
  have b := mt Finite.surjective_iff_bijective.mp e
  unfold Function.Surjective at b
  push Not at b
  obtain ⟨j,h⟩ := b
  apply sum_involution (fun (S : Finset (Fin n)) _ => symmDiff S {j})
  · intro S _
    have a : ∏ i, sign (symmDiff S {j}) (x i) = ∏ i, sign S (x i) :=
      prod_congr rfl fun i _ => by simp [sign,mem_symmDiff,h i]
    change weight S * (∏ i, sign S (x i)) +
      weight (symmDiff S {j}) * (∏ i, sign (symmDiff S {j}) (x i)) = 0
    rw [a,IntegralPermanent.flip,neg_mul,add_neg_cancel]
  · intro S _ _ g
    have d : j ∈ symmDiff S {j} ↔ j ∈ S := by rw [g]
    simp [mem_symmDiff] at d
  · exact fun _ _ => mem_univ _
  · exact fun _ _ => symmDiff_symmDiff_cancel_right _ _

theorem value_compl (x : I → I) (s : Finset I) : value x sᶜ = value x s := by
  unfold value
  rw [← prod_mul_distrib,← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by
    by_cases h : i ∈ s <;> by_cases b : x i ∈ s <;> simp [h,b]

end

end Mettapedia.Combinatorics.WitnessRigidity.PermutationCuts
