import MettapediaFourColor.LocalFaceSeparation
import Mettapedia.GraphTheory.FourColor.GoertzelV24InducedHexCorridorTypes

/-!
# Signs at openings, including unequal colours across a zero

Put a cyclic order on the three nonzero colours. A forward step
counts one, a backward step counts minus one, and a collapsed
corner counts zero. The local identity is an alternating boundary
sum modulo four. It uses no restrictions on the three face values.
-/
namespace FourColor.Augment.Local.Sign
open SimpleGraph Finset Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24InducedHexCorridorTypes GoertzelV24TwoEdgeCutMinimality
open GoertzelV24BridgelessFaceTwoSided
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

abbrev Quarter := ZMod 4

def turn (a b : Ink) : Quarter :=
  if a = 0 ∨ b = 0 ∨ a = b then 0
  else if (a,b) = ((0,1),(1,0)) ∨ (a,b) = ((1,0),(1,1)) ∨ (a,b) = ((1,1),(0,1))
    then 1 else -1

theorem flip : ∀ a b, turn a b + turn b a = 0 := by decide +kernel

/-- The three names are differences in the Klein group. -/
theorem boundary : ∀ a b c, turn (a + b) (b + c) =
    -(turn a b + turn b c + turn c a) := by decide +kernel

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
  (g : Geometry G)

def total (f : Sym2 V → Ink) : Quarter :=
  ∑ d : G.Dart, turn (f d.edge) (f (D.vertexRotation d).edge)

include sph g in
/-- Each physical edge is traversed twice, in opposite directions.
Interior contributions therefore cancel even when the flow has zeros. -/
theorem conserved {f : Sym2 V → Ink} (h : Boundary G f 0) : total D f = 0 := by
  obtain ⟨p,hp⟩ := FaceCut.integrate D sph g h
  let c (d : G.Dart) := p (dartOrbitFace D.toRotationSystem d)
  let r := D.vertexRotation
  have third (d : G.Dart) : r (r (r d)) = d :=
    rho_cube_apply_of_isCubic D.toRotationSystem sph.spherical.cubic sph.vertexRotationCyclic d
  have right (d : G.Dart) : c (r d) = c d.symm :=
    congrArg p (dartOrbitFace_phi_eq D.toRotationSystem d.symm)
  have read (d : G.Dart) : f d.edge = c d + c (r d) := by
    rw [right]
    exact (hp d).symm
  let t (d : G.Dart) := turn (c d) (c (r d))
  have zero : ∑ d, t d = 0 := by
    apply Finset.sum_involution (fun d _ => d.symm)
    · intro d _
      simp only [t,right,Dart.symm_symm]
      exact flip _ _
    · exact fun d _ _ e => d.adj.ne (congrArg (fun u : G.Dart => u.fst) e.symm)
    · exact fun d _ => d.symm_symm
    exact fun _ _ => mem_univ _
  have local_eq (d : G.Dart) :
      turn (f d.edge) (f (r d).edge) = -(t d + t (r d) + t (r (r d))) := by
    rw [read,read,boundary]
    simp only [t,third]
  change ∑ d, turn (f d.edge) (f (r d).edge) = 0
  simp_rw [local_eq]
  rw [sum_neg_distrib,sum_add_distrib,sum_add_distrib,Equiv.sum_comp r (fun d => t (r d)),
    Equiv.sum_comp r t,zero]
  simp

include sph g in
theorem single {f : Sym2 V → Ink} {x y : V} (h : Single G x y f) : total D f = 0 :=
  conserved D sph g h.sum

end
end FourColor.Augment.Local.Sign
