import MettapediaFourColor.EdgeTurnSigns

/-!
# A two-colouring beneath a ternary edge field

A triangle with ordinary edge names sees one of each. A marked
edge collapses both its incident triangles to the name zero.
Away from zero the edges separate two regions of opposite bits.
-/
namespace FourColor.TriangleInk
open SimpleGraph Finset Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24StellarDualStructure EulerianSphere
open SphericalTurns EdgeTurn GoertzelV24FaceDualConnectedness
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

def count (c : Bool) : ℕ := if c then 1 else 0

def Cell (a b c : K) (i j k : Bool) : Prop :=
  (a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ i = false ∧ j = false ∧ k = false) ∨
  (a = 0 ∧ b = 0 ∧ c = 0 ∧ count i + count j + count k = 1)

instance decCell (a b c : K) (i j k : Bool) : Decidable (Cell a b c i j k) := by
  unfold Cell
  infer_instance

def side (a b : K) : F2 := if a ≠ 0 ∧ b ≠ 0 then 1 else 0

def cross (a : K) : F2 := if a = 0 then 0 else 1

theorem corner : ∀ a b c i j k, Cell a b c i j k →
    side c a + side a b = cross a := by decide +kernel

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (geo : Geometry R)

def Marked (x : E → K) (m : E → Bool) : Prop :=
  ∀ d, Cell (x (R.edgeOf d)) (x (R.edgeOf (R.phi d))) (x (R.edgeOf (R.phi (R.phi d))))
    (m (R.edgeOf d)) (m (R.edgeOf (R.phi d))) (m (R.edgeOf (R.phi (R.phi d))))

def Bits (x : E → K) (p : V → F2) : Prop :=
  ∀ d, p (R.vertOf d) + p (R.vertOf (R.alpha d)) = cross (x (R.edgeOf d))

include geo in
theorem bits {x m} (h : Marked R x m) : ∃ p, Bits R x p := by
  let z (d : R.D) := side (x (R.edgeOf (R.phi (R.phi d)))) (x (R.edgeOf d))
  have around (d : R.D) : z d + z (R.phi d) = cross (x (R.edgeOf d)) := by
    dsimp only [z]
    rw [EulerianDartGeometry.triangular R geo]
    exact corner _ _ _ _ _ _ (h d)
  have both (d : R.D) : z (R.alpha d) + z (R.rho d) = cross (x (R.edgeOf d)) := by
    have eq := around (R.alpha d)
    change z (R.alpha d) + z (R.rho (R.alpha (R.alpha d))) = _ at eq
    rwa [R.alpha_involutive,R.edge_alpha] at eq
  have fit : Agrees R z := by
    intro d
    change z (R.alpha d) + z (R.phi d) = z d + z (R.rho d)
    have eq := (around d).trans (both d).symm
    revert eq
    generalize z d = a, z (R.phi d) = b, z (R.alpha d) = c, z (R.rho d) = e
    exact (by decide +kernel : ∀ a b c e : F2, a + b = c + e → c + b = a + e) a b c e
  obtain ⟨p,q,hp⟩ := lift R geo fit
  refine ⟨p,fun d => ?_⟩
  have eq := around d
  rw [hp,hp,dartOrbitFace_phi_eq,add_add_add_comm,zmod2_add_self,add_zero] at eq
  change _ + p (R.vertOf (R.rho (R.alpha d))) = _ at eq
  rwa [R.vert_rho] at eq

end
end FourColor.TriangleInk
