import Mettapedia.Combinatorics.WitnessRigidity.AddressMixView

/-!
# Completion of an arbitrary partial assignment for an additive address
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AddressMix
open Finset CrossRead
open scoped Classical

noncomputable section

variable {I X : Type} [AddCommGroup X] {P : Finset I} {x y : Bits I}

def splice {I : Type} (P : Finset I) (x y : Bits I) : Bits I :=
  fun i => if i ∈ P then x i else y i

theorem on_set {i : I} (h : i ∈ P) : splice P x y i = x i := ite_eq_left h
theorem off_set {i : I} (h : i ∉ P) : splice P x y i = y i := ite_eq_right h

theorem join [Fintype I] (w : I → X) (P : Finset I) (x y : Bits I) :
    sumBits w univ (splice P x y) = sumBits w P x + sumBits w Pᶜ y := by
  unfold sumBits
  rw [← sum_add_sum_compl P]
  refine congrArg₂ (· + ·) (sum_congr rfl ?_) (sum_congr rfl ?_)
  · intro j hj
    rw [on_set hj]
  intro j hj
  rw [off_set (mem_compl.mp hj)]

theorem point (w : I → X) {i : I} (hi : i ∈ P) :
    sumBits w P (fun j => decide (j = i)) = w i := by
  unfold sumBits
  rw [sum_eq_single_of_mem i hi]
  · simp
  intro j _ h
  simp [h]

theorem payload (w : I → X) (P : Finset I) (x : Bits I) :
    (sumBits (withParity w) P x).2 = sumBits w P x := by
  simp only [sumBits,Prod.snd_sum]
  apply sum_congr rfl
  intro i _
  cases x i <;> rfl

theorem check (w : I → X) (P : Finset I) (x : Bits I) :
    (sumBits (withParity w) P x).1 = ∑ i ∈ P, toField x i := by
  simp only [sumBits,Prod.fst_sum]
  apply sum_congr rfl
  intro i _
  unfold toField
  cases x i <;> rfl

end

end Mettapedia.Combinatorics.WitnessRigidity.AddressMix
