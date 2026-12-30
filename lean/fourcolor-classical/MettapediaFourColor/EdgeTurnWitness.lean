import MettapediaFourColor.EdgeTurnSigns

/-!
# What the shared bit means in the reconstructed colouring
-/
namespace FourColor.EdgeTurn
open SimpleGraph Finset Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24StellarDualStructure EulerianSphere
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (geo : Geometry R)

open SphericalTurns GoertzelV24FaceDualConnectedness
open HeawoodAssembly (triangle name chart)

/-- The vertex opposite the undirected edge in the left face. -/
def tip (d : R.D) := R.vertOf (R.phi (R.phi d))

def Displays (p : V → Color) (b : R.D → F2) :=
  ∀ d, b d = 1 ↔ p (tip R d) = p (tip R (R.alpha d))

theorem target (d : R.D) : R.vertOf (R.phi d) = R.vertOf (R.alpha d) :=
  R.vert_rho _

/-- Two steps in a triangle read the remaining two Klein names. -/
theorem ends : ∀ (i j k l : K) (u v : F2),
    j - i = sign u → k - i = sign v → l - k = sign v →
    (u + v = 1 ↔ name j = name l) := by decide +kernel

include geo in
theorem tips (p : V → Color) (t : R.D → F2) (face : ∀ d, t (R.phi d) = t d)
    (x : R.D → K) (back : ∀ d, x (R.alpha d) = x d)
    (eq : ∀ d, p (R.vertOf d) + p (R.vertOf (R.alpha d)) = name (x d))
    (step : ∀ d, x (R.phi d) - x d = sign (t d)) (d : R.D) :
    t d + t (R.alpha d) = 1 ↔ p (tip R d) = p (tip R (R.alpha d)) := by
  have t2 := step (R.alpha d)
  rw [back] at t2
  have t3 := step (R.phi (R.alpha d))
  rw [face] at t3
  rw [ends _ _ _ _ _ _ (step d) t2 t3,← eq,← eq,← target R (R.phi d),
    ← target R (R.phi (R.phi (R.alpha d))),EulerianDartGeometry.triangular R geo,
    target R d]
  unfold tip
  rw [add_comm (p (R.vertOf (R.phi (R.phi (R.alpha d))))),add_right_inj]

variable (simple : Function.Injective R.endpoints)
include geo simple

/-- All edge bits are realized simultaneously, including the zero bits. -/
theorem paint {b : R.D → F2} (h : Local R b) :
    ∃ C : (rotationPrimalGraph R).Coloring Color, Displays R C b := by
  obtain ⟨t,h,v⟩ := signing R geo h
  obtain ⟨x,w,C,q,k⟩ := HeawoodAssembly.assemble R geo simple h
  have eq (d) : C (R.vertOf d) + C (R.vertOf (R.alpha d)) = name (x (R.edgeOf d)) := by
    have left : triangle R d (R.vertOf d) := .inl rfl
    have right : triangle R d (R.vertOf (R.alpha d)) := .inr (.inl (target R d).symm)
    rw [k d _ left,k d _ right,add_add_add_comm,Color.add_self,zero_add]
    exact HeawoodAssembly.seam R geo simple h x q d d left right
  refine ⟨C,fun d => ?_⟩
  rw [← v]
  exact tips R geo C (fun e => t (dartOrbitFace R e))
    (fun e => congrArg t (dartOrbitFace_phi_eq R e))
    (fun e => x (R.edgeOf e)) (by simp [R.edge_alpha]) eq q d

end
end FourColor.EdgeTurn
