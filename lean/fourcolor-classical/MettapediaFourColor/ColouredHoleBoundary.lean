import MettapediaFourColor.ThreeColourEvenDegrees
import MettapediaFourColor.TriangularFlipRim

/-!
# Colour-compatible pentagonal and hexagonal ear choices

Only the boundary word is examined. Every properly three-coloured
pentagon has a colour used at exactly one position. Every properly
three-coloured hexagon using all three colours has an ear whose two
endpoints differ. The native interpretation preserves one whole colouring.
-/
namespace FourColor.ColouredHoleBoundary
open Mettapedia.GraphTheory.FourColor EulerianSphere EulerianDartGeometry
open GoertzelV24FaceDualConnectedness Equiv Equiv.Perm FanHoleStar TriangularFlip
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

/-- The singleton colour is a valid root for the pentagonal fan. -/
theorem pentagon_root (c : Fin 5 → Fin 3)
    (proper : ∀ i, c i ≠ c (i+1)) :
    ∃ j, ∀ i, c i = c j → i = j := by
  revert c
  decide +kernel

/-- If every opposite pair agreed, the hexagon would use only two colours. -/
theorem hexagon_ear (c : Fin 6 → Fin 3)
    (proper : ∀ i, c i ≠ c (i+1)) (all : Function.Surjective c) :
    ∃ j, c (j-1) ≠ c (j+1) := by
  revert c
  decide +kernel

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (geometry : Geometry R)
  (C : (rotationPrimalGraph R).Coloring (Fin 4))

/-- The omitted colour is excluded by the actual hub edges. -/
def rimColour {n : ℕ} [NeZero n] (d : R.D) (hub : C (R.vertOf d) = 3)
    (i : Fin n) : Fin 3 :=
  ⟨(C (neighbour R d i)).val,by
    have ne := C.valid (FanHoleStar.neighbour_adjacent R d i)
    rw [hub] at ne
    have bound := (C (neighbour R d i)).isLt
    have different : (C (neighbour R d i)).val ≠ 3 := by
      intro same
      apply ne
      exact (Fin.ext same).symm
    omega⟩

@[simp] theorem rimColour_value {n : ℕ} [NeZero n] (d : R.D)
    (hub : C (R.vertOf d) = 3) (i : Fin n) :
    (rimColour R C d hub i).castSucc = C (neighbour R d i) := by
  apply Fin.ext
  rfl

include geometry in
theorem rimColour_proper {n : ℕ} [NeZero n] (d : R.D)
    (arity : degree R (R.vertOf d) = n) (allowed : n = 5 ∨ n = 6)
    (hub : C (R.vertOf d) = 3) (i : Fin n) :
    rimColour R C d hub i ≠ rimColour R C d hub (i+1) := by
  have edge := ThreeColourEvenDegrees.consecutive R geometry (spoke R d i)
  rw [rotate R d geometry arity allowed] at edge
  intro same
  apply C.valid edge
  change C (neighbour R d i) = C (neighbour R d (i+1))
  simpa only [rimColour_value] using congrArg Fin.castSucc same

/-- A diagonal flip keeps the supplied complete colouring precisely when
its two new endpoints have different colours. -/
def flipColouring (d : R.D) (distinct : Function.Injective (corner R d))
    (compatible : C (corner R d 2) ≠ C (corner R d 3)) :
    (rotationPrimalGraph (flipped R d geometry distinct)).Coloring (Fin 4) := by
  refine .mk C ?_
  rintro _ _ ⟨x,rfl,rfl⟩
  change C (flipLabel R d x) ≠ C (flipLabel R d (R.alpha x))
  rw [flipLabel_eq R d geometry distinct,flipLabel_eq R d geometry distinct]
  by_cases forward : x = d
  · subst x
    simpa only [ite_true,R.alpha_involutive,R.alpha_fixfree,ite_false] using compatible
  · by_cases backward : x = R.alpha d
    · subst x
      simpa only [ite_true,R.alpha_involutive,R.alpha_fixfree,ite_false] using compatible.symm
    · have af : R.alpha x ≠ d := by
        intro same
        exact backward (by simpa only [R.alpha_involutive] using congrArg R.alpha same)
      have ab : R.alpha x ≠ R.alpha d := fun same => forward (R.alpha.injective same)
      simp only [forward,backward,af,ab,ite_false]
      exact C.valid ⟨x,rfl,rfl⟩

end
end FourColor.ColouredHoleBoundary
