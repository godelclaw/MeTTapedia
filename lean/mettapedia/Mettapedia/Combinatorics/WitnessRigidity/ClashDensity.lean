import Mettapedia.Combinatorics.WitnessRigidity.ClashTotal

/-!
# A section of an affine space by the sign cube

The square of its density among signs is at most its density among all
ternary strings.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Clash

open Lift

open Palette

variable {I Y : Type*} [Fintype I] [DecidableEq I] [AddCommGroup Y] [Module F Y]

omit [Fintype I] [DecidableEq I] in
theorem digits_inj : Function.Injective (digits (S := I)) := by
  intro x y g
  exact congrArg Prod.fst (full_inj (a₁ := (x,0)) (a₂ := (y,0)) (Prod.ext g rfl))

theorem section_density [DecidableEq Y] (H : Vec I →ₗ[F] Y) (b : Y) :
    3^Fintype.card I * (#{a : I → Bool | H (digits a) = b})^2 ≤
      4^Fintype.card I * #{x | H x = b} := by
  classical
  let S : Finset (I → Bool) := {a | H (digits a) = b}
  let U : Finset (Vec I) := {x | H x = b}
  change 3^_ * S.card^2 ≤ 4^_ * U.card
  by_cases n : S.Nonempty
  · obtain ⟨a,g⟩ := n
    have e : H (digits a) = b := (mem_filter.mp g).2
    let t (j : S) : H.ker := ⟨digits j.val - digits a,LinearMap.mem_ker.mpr
      (by rw [map_sub,e,(show H (digits j.val) = b from (mem_filter.mp j.property).2),sub_self])⟩
    have inj : Function.Injective t := fun j k h =>
      Subtype.ext (digits_inj (sub_left_inj.mp (congrArg Subtype.val h)))
    have v (j : S) : Signs (digits a + H.ker.subtype (t j)) := by
      change Signs (digits a + (digits j.val - digits a))
      rw [add_sub_cancel]
      exact digits_ne _
    have c := shifted H.ker.subtype (digits a) t inj v
    rw [Submodule.range_subtype,Submodule.ker_subtype,finrank_bot,pow_zero,mul_one,
      Fintype.card_coe] at c
    let f (z : H.ker) : U := ⟨z.val+digits a,mem_filter.mpr
      ⟨mem_univ _,by rw [map_add,LinearMap.mem_ker.mp z.property,e,zero_add]⟩⟩
    have u := Fintype.card_le_of_injective f (fun x y h =>
      Subtype.ext (add_right_cancel (congrArg Subtype.val h)))
    rw [Fintype.card_coe,Energy.pow_card] at u
    have r : finrank F H.ker ≤ Fintype.card I :=
      H.ker.finrank_le.trans_eq (finrank_pi _)
    obtain ⟨k,g⟩ := Nat.exists_eq_add_of_le r
    have cap : 3^Fintype.card I * (2^finrank F H.ker)^2 ≤
        4^Fintype.card I * 3^finrank F H.ker := by
      rw [g,pow_add,pow_add 4,pow_right_comm 2]
      calc
        _ ≤ 3^finrank F H.ker * 4^k * 4^finrank F H.ker := Nat.mul_le_mul_right _
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))
        _ = _ := by ring
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left c 2)).trans
      (cap.trans (Nat.mul_le_mul_left _ u))
  rw [not_nonempty_iff_eq_empty.mp n]
  simp

end Clash
end Mettapedia.Combinatorics.WitnessRigidity
