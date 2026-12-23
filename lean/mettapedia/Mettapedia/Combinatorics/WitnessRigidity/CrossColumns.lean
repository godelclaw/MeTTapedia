import Mettapedia.Combinatorics.WitnessRigidity.CrossLocal

/-!
# Restricting a Jacobian to one letter

At the six sign letters the vertical and radial derivatives are the
two columns of the local test. A shift in the background changes only
the two linear coefficients.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Cross.Ternary
open Finset Module
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq I]

def horizontal (i : I) : Word I := Pi.single i (0,1)
def upright (i : I) : Word I := Pi.single i (1,-1)

def quiet (L : Word I →ₗ[F] Y) (B : Word I →ₗ[F] Word I →ₗ[F] Y) :=
  ∀ c, signs c → ∀ i, vertical (jacobian L B c) i = 0 ∨ radial (jacobian L B c) c i = 0

def quietAt (L : Word I →ₗ[F] Y) (B : Word I →ₗ[F] Word I →ₗ[F] Y) (i : I) :=
  ∀ c, signs c → vertical (jacobian L B c) i = 0 ∨ radial (jacobian L B c) c i = 0

def background (p : Word I) (i : I) := p i = 0 ∧ ∀ j, j ≠ i → (p j).1 + (p j).2 ≠ 0

def crossTerm (B : Word I →ₗ[F] Word I →ₗ[F] Y) (u v : Word I) := B u v + B v u

variable {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y} {p : Word I} {i : I}

omit [DecidableEq I] in
theorem jac_add (L : Word I →ₗ[F] Y) (B : Word I →ₗ[F] Word I →ₗ[F] Y)
    (p w z : Word I) :
    jacobian L B (p+w) z = jacobian L B p z + crossTerm B w z := by
  simp only [jacobian,crossTerm,LinearMap.add_apply,LinearMap.flip_apply,map_add]
  abel

theorem at_letter_of (q : quietAt L B i) (h : background p i) {x y : F} (n : x ≠ 0) :
    let w := x • horizontal i + y • upright i
    let J := jacobian L B p
    J (upright i) + crossTerm B w (upright i) = 0 ∨ J w - B w w = 0 := by
  intro w J
  have we : w = Pi.single i (y,x-y) := by
    funext j
    by_cases t : j = i
    · simp [w,horizontal,upright,t,sub_eq_add_neg]
    · simp [w,horizontal,upright,t]
  have s : signs (p+w) := by
    intro j
    by_cases t : j = i
    · simpa [t,we,h.1] using n
    · simpa [we,t] using h.2 j t
  have e : (Pi.single i ((p+w) i) : Word I) = w := by simp [we,h.1]
  have a := q _ s
  simp only [vertical,radial,e,jac_add] at a
  simpa only [J,upright,crossTerm,twice,sub_eq_add_neg] using a

set_option maxHeartbeats 600000 in
theorem local_test_of (q : quietAt L B i) (h : background p i) :
    let H := horizontal i
    let V := upright i
    let J := jacobian L B p
    Local (J H) (J V) (B H H) (crossTerm B H V) (B V V) := by
  intro H V J
  have a : (1:F) ≠ 0 := one_ne_zero
  have b : (-1:F) ≠ 0 := neg_ne_zero.mpr a
  have r (x y : F) (e : x ≠ 0) := at_letter_of q h (y := y) e
  have d := twice (B (upright i) (upright i))
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  all_goals dsimp [H,V,J,crossTerm]
  · have u := r 1 0 a
    simpa [crossTerm] using u
  · have u := r 1 1 a
    simp only [crossTerm,one_smul,map_add,LinearMap.add_apply] at u
    rcases u with e|e
    · left; linear_combination (norm := abel) e - d
    · right; linear_combination (norm := abel) e
  · have u := r 1 (-1) a
    simp only [crossTerm,one_smul,neg_one_smul,map_add,LinearMap.add_apply,
      map_neg,LinearMap.neg_apply] at u
    rcases u with e|e
    · left; linear_combination (norm := abel) e + d
    · right; linear_combination (norm := abel) e
  · have u := r (-1) 0 b
    simpa [crossTerm,sub_eq_add_neg,add_comm] using u
  · have u := r (-1) 1 b
    simp only [crossTerm,one_smul,neg_one_smul,map_add,LinearMap.add_apply,
      map_neg,LinearMap.neg_apply] at u
    rcases u with e|e
    · left; linear_combination (norm := abel) e - d
    · right; linear_combination (norm := abel) e
  · have u := r (-1) (-1) b
    simp only [crossTerm,neg_one_smul,map_add,LinearMap.add_apply,
      map_neg,LinearMap.neg_apply] at u
    rcases u with e|e
    · left; linear_combination (norm := abel) e + d
    · right; linear_combination (norm := abel) e

theorem at_letter (q : quiet L B) (h : background p i) {x y : F} (n : x ≠ 0) :
    let w := x • horizontal i + y • upright i
    let J := jacobian L B p
    J (upright i) + crossTerm B w (upright i) = 0 ∨ J w - B w w = 0 :=
  at_letter_of (fun c t => q c t i) h n

theorem local_test (q : quiet L B) (h : background p i) :
    let H := horizontal i
    let V := upright i
    let J := jacobian L B p
    Local (J H) (J V) (B H H) (crossTerm B H V) (B V V) :=
  local_test_of (fun c t => q c t i) h

end Mettapedia.Combinatorics.WitnessRigidity.Cross.Ternary
