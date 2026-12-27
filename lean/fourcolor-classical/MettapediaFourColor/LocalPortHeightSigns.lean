import MettapediaFourColor.LocalPortHeightBundle
import Mettapedia.GraphTheory.FourColor.RotationClosedEdgePotential

/-!
# Choose opposite signs off the marked edges by walking on the sphere

Keep a sign when crossing a marked edge and change it otherwise.
Even parity of the unmarked edges on each facial boundary is precisely
what is needed to integrate this prescription.
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Fence
open Dual.Moment.Phase.Region.Splice.Barrier
open SimpleGraphDartRotation GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24BridgelessFaceTwoSided GoertzelV24FaceDualConnectedness
open GoertzelV24RotationTaitPotential
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G C : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
  {x y i j : V} {n d : ℕ} {a : Ink} {f q : Sym2 V → Ink}

def EvenRest (D : Data G) (C : SimpleGraph V) :=
  ∀ f, Even (((orbitFaceBoundary D.toRotationSystem f).filter fun e =>
    e.val ∉ C.edgeSet).card)

include sphere in
theorem assign (sub : C ≤ G) (ok : EvenRest D C) :
    ∃ r : V → F2, req G r = C := by
  let T := D.toRotationSystem
  let z := fun e : G.edgeSet => if e.val ∉ C.edgeSet then ((1,0) : Ink) else 0
  have two := BridgelessSphericalCubicMapData.orbitFacesTwoSided _ sphere
  have dual := orbitFaceInteriorDual_connected _ sphere.spherical.cubic
    sphere.primalConnected sphere.vertexRotationCyclic
  have closed (f : OrbitFace T) : ∑ e ∈ orbitFaceBoundary T f, z e = 0 := by
    unfold z
    rw [← Finset.sum_filter, Finset.sum_const]
    obtain ⟨k,s⟩ := ok f
    rw [s,add_smul,ink_twice]
  let r := fun v => (potential T z sphere.primalConnected (T.vertOf T.outer) v).1
  refine ⟨r,?_⟩
  · ext i j
    by_cases h : G.Adj i j
    · let m : G.Dart := ⟨(i,j),h⟩
      have u := congrArg Prod.fst (RotationClosedEdgePotential.potential_difference
        T two dual sphere.primalConnected sphere.spherical.euler z closed (T.vertOf T.outer) m)
      change r i + r j = (z ⟨s(i, j),h⟩).1 at u
      change G.Adj i j ∧ r i = r j ↔ _
      rw [and_iff_right h]
      by_cases k : C.Adj i j
      · rw [iff_true_intro k,iff_true]
        exact (show ∀ x y : F2, x+y=0 → x=y by decide +kernel) _ _
          (by simpa [z,k] using u)
      rw [iff_false_intro k,iff_false]
      exact (show ∀ x y : F2, x+y=1 → x≠y by decide +kernel) _ _
        (by simpa [z,k] using u)
    exact ⟨fun e => (h e.1).elim,fun e => (h (sub e)).elim⟩

include sphere in
theorem signs (pair : PairingChange G C) (ok : EvenRest D C) :
    ∃ r : V → F2, req G r = C ∧ Good G r := by
  obtain ⟨r,t⟩ := assign sphere pair.sub ok
  refine ⟨r,t,?_⟩
  unfold Good
  rw [t]
  exact pair

end Fence

end
end FourColor.Augment.Local.Port.Height
