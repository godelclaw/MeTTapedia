import Mettapedia.Combinatorics.WitnessRigidity.ClashPure

/-!
# Counting witnesses with arbitrary interactions with the first input
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Clash

open Lift

open Energy Palette
variable {X Y Z I : Type*} [Fintype X] [Fintype Z] [AddCommGroup Y] [Module F Y]
  [DecidableEq Y] [Fintype Y] [Fintype I] [DecidableEq I]

def hits (u : X → Y) (v : Z → Y) : ℤ := ∑ x, ∑ z, if u x = v z then 1 else 0

omit [Fintype Y] in
theorem hits_formula [Fintype (Y →ₗ[F] F)] (u : X → Y) (v : Z → Y) :
    (∑ f : Y →ₗ[F] F, cross (f ∘ u) (f ∘ v)) =
      (2 * Fintype.card (Y →ₗ[F] F) : ℤ) * hits u v := by
  simp only [cross,Function.comp_apply,← map_sub,hits]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro x _
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro y _
  rw [orthogonal]
  simp [sub_eq_zero,mul_ite]

omit [Fintype Y] [Module F Y] [AddCommGroup Y] in
theorem hit_lower (u : X → Y) (v : Z → Y) (ok : ∀ x, ∃ z, u x = v z) :
    (Fintype.card X : ℤ) ≤ hits u v := by
  have b (x) : 1 ≤ ∑ z, if u x = v z then (1:ℤ) else 0 := by
    obtain ⟨z,e⟩ := ok x
    have d := single_le_sum (f := fun z => if u x = v z then (1:ℤ) else 0)
      (fun i _ => by split <;> decide) (mem_univ z)
    simpa only [e,↓reduceIte] using d
  simpa only [hits,sum_const,card_univ,nsmul_eq_mul,mul_one] using
    sum_le_sum (s := univ) (fun x _ => b x)

omit [Fintype Y] [Module F Y] [AddCommGroup Y] in
theorem cover (P : Input I → Y) (T : Vec I × Z → Y)
    (s : ∀ x, Signs x → ∀ y, ∃ z, P (x,y) = T (x,z)) :
    (6:ℤ)^Fintype.card I ≤ ∑ a : I → Bool, hits (fun y => P (digits a,y))
      (fun z => T (digits a,z)) := by
  have g (a : I → Bool) :=
    hit_lower (fun y => P (digits a,y)) (fun z => T (digits a,z)) (s _ (digits_ne a))
  have b := sum_le_sum (s := univ) (fun a _ => g a)
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_fun,ZMod.card,Nat.cast_pow,Nat.cast_pow,← mul_pow] at b
  exact b

end Clash
end Mettapedia.Combinatorics.WitnessRigidity
