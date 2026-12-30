import MettapediaFourColor.HexTurnCutRank
import MettapediaFourColor.HeawoodAssembly

/-!
# Comparing the two local readings of each edge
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
  (R : RotationSystem V E) (geo : Geometry R)

/-- A dart names the corner on its face at its initial vertex.
The next corner around that vertex is on the other face of this edge. -/
def jumps (x : R.D → F2) (d : R.D) := x d + x (R.rho d)

def Agrees (x : R.D → F2) : Prop :=
  ∀ d, jumps R x (R.alpha d) = jumps R x d

def both : (V ⊕ OrbitFace R → F2) →ₗ[F2] (R.D → F2) where
  toFun p d := p (.inl (R.vertOf d)) + p (.inr (dartOrbitFace R d))
  map_add' x y := by funext d; simp only [Pi.add_apply]; abel
  map_smul' t x := by funext d; simp [mul_add]

def rim : (E → F2) →ₗ[F2] (R.D → F2) where
  toFun q d := q (R.edgeOf d) + q (R.edgeOf (R.rho.symm d))
  map_add' x y := by funext d; simp only [Pi.add_apply]; abel
  map_smul' t x := by funext d; simp [mul_add]

theorem across (d : R.D) : dartOrbitFace R (R.rho d) = dartOrbitFace R (R.alpha d) := by
  simpa only [RotationSystem.phi,Equiv.Perm.mul_apply,R.alpha_involutive]
    using dartOrbitFace_phi_eq R (R.alpha d)

theorem jump_both (p : V ⊕ OrbitFace R → F2) (d : R.D) :
    jumps R (both R p) d = p (.inr (dartOrbitFace R d)) +
      p (.inr (dartOrbitFace R (R.alpha d))) := by
  change _ + (p (.inl (R.vertOf (R.rho d))) + p (.inr (dartOrbitFace R (R.rho d)))) = _
  rw [across,R.vert_rho]
  change (p (.inl (R.vertOf d)) + p (.inr (dartOrbitFace R d))) + _ = _
  rw [add_add_add_comm,zmod2_add_self,zero_add]

theorem agree_both (p : V ⊕ OrbitFace R → F2) : Agrees R (both R p) := by
  intro d
  rw [jump_both,jump_both,R.alpha_involutive,add_comm]

theorem annihilate {x : R.D → F2} (agree : Agrees R x) (q : E → F2) :
    x ⬝ᵥ rim R q = 0 := by
  have move : (∑ d, x d * q (R.edgeOf (R.rho.symm d))) =
      ∑ d, x (R.rho d) * q (R.edgeOf d) := by
    symm
    simpa only [Equiv.symm_apply_apply] using
      Equiv.sum_comp R.rho (fun d => x d * q (R.edgeOf (R.rho.symm d)))
  change (∑ d, x d * (q (R.edgeOf d) + q (R.edgeOf (R.rho.symm d)))) = 0
  simp_rw [mul_add]
  rw [sum_add_distrib,move,← sum_add_distrib]
  simp_rw [← add_mul]
  change (∑ d, jumps R x d * q (R.edgeOf d)) = 0
  apply sum_involution (fun d _ => R.alpha d)
  · intro d _
    rw [agree,R.edge_alpha,zmod2_add_self]
  · exact fun d _ _ eq => R.no_self_loops d (congrArg R.vertOf eq.symm)
  · exact fun d _ => mem_univ _
  exact fun d _ => R.alpha_involutive _

end
end FourColor.EdgeTurn
