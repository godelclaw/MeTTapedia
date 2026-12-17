import Mettapedia.Combinatorics.WitnessRigidity.EnergyTrace

/-!
# Exact tensorization of scalar actions
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Energy

open Lift

variable {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X]

theorem scale (w : I → X → ℤ) (l : I → X → F) (t : I → ℤ)
    (act : ∀ i c, ∑ x, w i x * tr (c + l i x) = t i * tr c)
    (b : F) (S : Finset I) :
    (Fintype.card X : ℤ)^S.card * (∑ a, part w l b S a) =
      (∏ i ∈ S, t i) * ((Fintype.card X : ℤ)^(Fintype.card I) * tr b) := by
  induction S using Finset.induction_on with
  | empty => simp [part]
  | insert i S hi ih =>
    rw [card_insert_of_notMem hi,pow_succ,mul_assoc,sweep hi w l (t i) (act i),
      mul_left_comm,ih,prod_insert hi,mul_assoc]

theorem tensor [Nonempty X] (w : I → X → ℤ) (l : I → X → F) (t : I → ℤ)
    (act : ∀ i c, ∑ x, w i x * tr (c + l i x) = t i * tr c)
    (b : F) :
    (∑ a : I → X, (∏ i, w i (a i)) * tr (b + ∑ i, l i (a i))) =
      (∏ i, t i) * tr b := by
  have g := scale w l t act b univ
  rw [card_univ,mul_left_comm (∏ i, t i)] at g
  have p := Fintype.card_pos (α := X)
  exact mul_left_cancel₀ (pow_ne_zero _ (by exact_mod_cast p.ne' : (Fintype.card X : ℤ) ≠ 0)) g

variable [AddCommGroup X] [Module F X]

def component (L : (I → X) →ₗ[F] F) (i : I) := L ∘ₗ LinearMap.single F (fun _ => X) i

omit [Fintype X] in
theorem expand (L : (I → X) →ₗ[F] F) (a : I → X) : L a = ∑ i, component L i (a i) := by
  have e : (∑ i, Pi.single i (a i)) = a := by
    ext i
    rw [Finset.sum_apply,Fintype.sum_pi_single]
  change L a = ∑ i, L (Pi.single i (a i))
  rw [← map_sum,e]

end Energy
end Mettapedia.Combinatorics.WitnessRigidity
