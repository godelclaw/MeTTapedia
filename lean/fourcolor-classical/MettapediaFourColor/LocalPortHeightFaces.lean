import MettapediaFourColor.LocalPortHeightLines

/-!
# A matching that pairs the pentagons across edges

On a graph of facial girth at least five this equation asks for
one mark at every pentagon and none at any other face. It also
requires that all other faces be hexagons.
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

open GoertzelV24OrbitFaceTwoSided

def hits (D : Data G) (C : SimpleGraph V) (u : OrbitFace D.toRotationSystem) :=
  ((orbitFaceBoundary D.toRotationSystem u).filter fun e => e.val ∈ C.edgeSet).card

def Paired (D : Data G) (C : SimpleGraph V) :=
  ∀ u, (orbitFaceBoundary D.toRotationSystem u).card + hits D C u = 6

theorem Paired.even (h : Paired D C) : EvenRest D C := by
  intro u
  have b := h u
  unfold hits at b
  have k := Finset.card_filter_add_card_filter_not
    (s := orbitFaceBoundary D.toRotationSystem u) fun e => e.val ∈ C.edgeSet
  exact ⟨3 - ((orbitFaceBoundary D.toRotationSystem u).filter
    fun e => e.val ∈ C.edgeSet).card, by omega⟩

def marked (G C : SimpleGraph V) [DecidableRel G.Adj] :=
  Finset.univ.filter fun t : G.Dart => C.Adj t.fst t.snd

include sphere in
theorem total : ∑ u, hits D C u = (marked G C).card := by
  let R := D.toRotationSystem
  have simple := orbitFaceBoundarySimple_of_twoSided R
    (BridgelessSphericalCubicMapData.orbitFacesTwoSided _ sphere)
  let weight := fun t : G.Dart => if C.Adj t.fst t.snd then (1:ℕ) else 0
  calc
    _ = ∑ u, ∑ t ∈ orbitFaceDarts R u, weight t := by
      apply Finset.sum_congr rfl
      intro u _
      unfold hits
      rw [Finset.card_eq_sum_ones,Finset.sum_filter,orbitFaceBoundary,
        Finset.sum_image (Finset.card_image_iff.mp (simple u))]
      apply Finset.sum_congr rfl
      intro t _
      unfold weight
      exact if_congr (show (R.edgeOf t).val ∈ C.edgeSet ↔ C.Adj t.fst t.snd from Iff.rfl) rfl rfl
    _ = ∑ t, weight t := Finset.sum_fiberwise Finset.univ (dartOrbitFace R) _
    _ = _ := by
      unfold weight marked
      rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]

end Fence

end
end FourColor.Augment.Local.Port.Height
