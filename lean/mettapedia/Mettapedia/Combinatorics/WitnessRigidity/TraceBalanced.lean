import Mettapedia.Combinatorics.WitnessRigidity.TraceLetter

/-!
# Every output class has zero first moments at the dimension threshold
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Trace
open scoped Classical
open Finset Module Locus
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

variable {b : Vec J} {L : Word I →ₗ[F] Vec J} {Q : Quad (Word I) (Vec J)}

def Separated (P : Word I → Vec J) :=
  ∀ x y, P x = P y → accept x = accept y

omit [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem factors {P : Word I → Vec J} (s : Separated P) : Factors P accept := by
  let g (y : Vec J) := if h : ∃ x, P x = y then accept h.choose else 0
  refine ⟨g,fun x => ?_⟩
  have t : ∃ z, P z = P x := ⟨x,rfl⟩
  rw [show g (P x) = accept t.choose from dite_eq_left t]
  exact s _ _ t.choose_spec.symm

theorem balanced (small : Fintype.card J ≤ Fintype.card I)
    (s : Separated (value b L Q)) (i : I ⊕ I) :
    (∀ y, push (value b L Q) (fun x => x i) y = 0) ∧
    (∀ y, push (value b L Q) (fun _ => 1) y ≠ 0) := by
  have t : 2*Fintype.card J ≤ Fintype.card (I ⊕ I) := by rw [Fintype.card_sum]; omega
  exact quadratic_neutral t (factors s) total i
    (odd_zero (f := fun x => x i) (fun _ => rfl))

theorem test (small : Fintype.card J ≤ Fintype.card I)
    (s : Separated (value b L Q)) (i : I ⊕ I) (g : Vec J → F) :
    avg (fun x => x i * g (value b L Q x)) = 0 := by
  simpa only [avg,mul_assoc] using vanish_on (factors s) (balanced small s i).1 g

omit [DecidableEq J] [Fintype J] in
theorem avg_mul (a : F) (f : Word I → F) : avg (fun x => a * f x) = a * avg f := by
  simp only [avg,mul_left_comm (accept _) a,← mul_sum]

omit [DecidableEq J] [Fintype J] in
theorem symmetric_test {f g : Word I → F} (a : F) (ne : a ≠ 0)
    (h : avg f = 0) (e : ∀ x, f x + f (-x) = a * g x) : avg g = 0 := by
  have z : avg (fun x => f x + f (-x)) = 0 := by
    have r := (reflect f).trans h
    simp only [avg,mul_add,sum_add_distrib] at h r ⊢
    rw [h,r,add_zero]
  simp_rw [e,avg_mul] at z
  exact (mul_eq_zero.mp z).resolve_left ne

end Mettapedia.Combinatorics.WitnessRigidity.Trace
