import Mathlib.Tactic.FinCases
import Mettapedia.Combinatorics.WitnessRigidity.OptimalParameters
import Mettapedia.Combinatorics.WitnessRigidity.SevenWords

/-!
# Sharpness even with arbitrary ternary coordinates

At seven quarters five parameters are necessary for the seven words.
The first five physical bits supply them.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Seven

open Filtration Module

private def coord (i : Fin 5) (x : Finset I) : F := 1 - bit F (i.castLE (show 5 ≤ 7 by decide)) x

private theorem independent (a : F × (Fin 5 → F))
    (h : ∀ x, table x ≠ 0 → a.1 + ∑ j, coord j x * a.2 j = 0) : a = 0 := by
  have t (x : Finset I) (hx : x ∈ points) := h x ((accepts_iff x).mp hx)
  have z : a.1 = 0 := by
    simpa [coord,bit,A,Fin.sum_univ_succ] using t A (by decide)
  have z0 : a.2 0 = 0 := by
    simpa [z,coord,bit,D,Fin.sum_univ_succ] using t D (by decide)
  have z1 : a.2 1 = 0 := by
    simpa [z,coord,bit,E,Fin.sum_univ_succ] using t E (by decide)
  have z3 : a.2 3 = 0 := by
    simpa [z,coord,bit,H,Fin.sum_univ_succ] using t H (by decide)
  have z4 : a.2 4 = 0 := by
    simpa [z,z0,z1,coord,bit,C,Fin.sum_univ_succ] using t C (by decide)
  have z2 : a.2 2 = 0 := by
    simpa [z,z4,coord,bit,G,Fin.sum_univ_succ] using t G (by decide)
  apply Prod.ext z
  funext i
  fin_cases i <;> first | exact z0 | exact z1 | exact z2 | exact z3 | exact z4

theorem dimension_lower : 6 ≤ finrank F (readings table) := by
  exact readings_lower (z := coord) (fun _ => (LinearForm.const _).sub (LinearForm.bit ..))
    independent

theorem affine_lower {J : Type*} [Fintype J] (z : J → Finset I → F)
    (param : ∀ i, ∃ c : F, ∃ b : J → F, ∀ x ∈ points,
      bit F i x = c + ∑ j, z j x * b j) : 5 ≤ Fintype.card J := by
  have h : finrank F (readings table) ≤ 1 + Fintype.card J := by
    apply readings_upper z
    intro i
    obtain ⟨c,b,e⟩ := param i
    exact ⟨c,b,fun x hx => e x ((accepts_iff x).mpr hx)⟩
  have := dimension_lower
  omega

theorem projection_lower {T : Finset I} (a : AffineProjection table T) :
    5 ≤ T.card := by
  have := physical_upper a
  have := dimension_lower
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1300000 in
theorem first_five : AffineProjection table {0,1,2,3,4} := by
  let S : Finset I := {0,1,2,3,4}
  intro i
  by_cases mem : i ∈ S
  · exact ⟨_,LinearForm.bit F i,fun x _ => by change bit F i (x ∩ S) = _; simp [bit,mem]⟩
  have sides : i = 5 ∨ i = 6 := by revert i; decide
  rcases sides with rfl|rfl
  · refine ⟨_,((LinearForm.bit F (3 : I)).add (LinearForm.bit F 4)).sub (LinearForm.bit F 2),?_⟩
    have e : ∀ x ∈ points, bit F 3 (x ∩ S) + bit F 4 (x ∩ S) - bit F 2 (x ∩ S) =
        bit F 5 x := by decide
    exact fun x hx => e x ((accepts_iff x).mpr hx)
  refine ⟨_,(((LinearForm.bit F (0 : I)).add (LinearForm.bit F 1)).add (LinearForm.bit F 3)).add
    (LinearForm.bit F 4),?_⟩
  have e : ∀ x ∈ points, bit F 0 (x ∩ S) + bit F 1 (x ∩ S) + bit F 3 (x ∩ S) +
      bit F 4 (x ∩ S) = bit F 6 x := by decide
  exact fun x hx => e x ((accepts_iff x).mpr hx)

theorem dimension_eq : finrank F (readings table) = 6 := by
  apply le_antisymm _ dimension_lower
  exact (physical_upper first_five).trans (by decide)

end Seven

end Mettapedia.Combinatorics.WitnessRigidity
