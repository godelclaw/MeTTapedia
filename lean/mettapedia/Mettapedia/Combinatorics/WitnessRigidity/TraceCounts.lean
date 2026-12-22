import Mettapedia.Combinatorics.WitnessRigidity.TraceHomogeneous

/-!
# Nonzero and equal fibre counts modulo three
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Trace
open scoped Classical
open Finset Module Locus
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

variable {b : Vec J} {L : Word I →ₗ[F] Vec J} {Q : Quad (Word I) (Vec J)}

omit [DecidableEq J] in
theorem count (P : Word I → Vec J) (y : Vec J) :
    push P (fun _ => 1) y = (↑(#(univ.filter (fun x => P x = y))) : F) := by
  simp [push_test]

theorem constant_count (small : Fintype.card J ≤ Fintype.card I)
    (s : Separated (value b L Q)) :
    ∃ c : F, c ≠ 0 ∧ ∀ y, (↑(#(univ.filter (fun x => value b L Q x = y))) : F) = c := by
  let P := value b L Q
  have t := quadratic_trace (b := b) (L := L) (Q := Q)
    (by rw [Fintype.card_sum]; omega) (constant 1 0)
  have f (y z : Vec J) : push P (fun _ => 1) y = push P (fun _ => 1) z :=
    degree_zero t y z
  have a := transfer (factors s) total (f := fun _ => 0)
    (by intros; simp [push]) (by simp) f
  refine ⟨_,a.2 0,fun y => ?_⟩
  rw [← count]
  exact f y 0

theorem onto (small : Fintype.card J ≤ Fintype.card I)
    (s : Separated (value b L Q)) : Function.Surjective (value b L Q) := by
  obtain ⟨c,n,a⟩ := constant_count small s
  intro y
  by_contra! h
  have u := a y
  simp [h] at u
  exact n u.symm

theorem minimum (small : Fintype.card J ≤ Fintype.card I)
    (s : Separated (value b L Q)) : Fintype.card J = Fintype.card I := by
  obtain ⟨c,n,a⟩ := constant_count small s
  have e := a 0
  rw [← count] at e
  by_contra! h
  have z := push_zero (components b L Q) (constant 1 0) (by rw [Fintype.card_sum]; omega)
  rw [z,Pi.zero_apply] at e
  exact n e.symm

end Mettapedia.Combinatorics.WitnessRigidity.Trace
