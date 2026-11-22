import MettapediaFourColor.FourCycleShoreTraceClosure
import MettapediaFourColor.FourCycleShoreReconstruction
import MettapediaFourColor.FourCycleNativeDegreeSum

/-!
# Actual four-cycle shores supply joint complete reconstruction

Both full diagonal colourings are used on each actual induced shore.
Disk geometry supplies their ordered Kempe closure. The resulting common
boundary witness glues through the proved source cover and no-cross law.
The four smaller colourings remain explicit inputs to this gluing theorem.
-/
namespace FourColor.FourCycleGeometricGluing

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)
  (C : cycleGraph 4 ↪g G) (side : OrbitFace rotation.toRotationSystem → Prop)
  (cut : NativeFaceSideRotation.Cut rotation.toRotationSystem side (FourCycleNativeDisk.cut C))

local notation "p" => InducedFourCycleShores.walk C
local notation "L" => CycleFaceShores.left rotation p side
local notation "R" => CycleFaceShores.left rotation p (fun f => ¬ side f)
local notation "A" => G.induce (L : Set V)
local notation "B" => G.induce (R : Set V)
local notation "leftPoint" => FourCycleOrderedFillings.point rotation C side
local notation "rightPoint" => FourCycleOrderedFillings.point rotation C (fun f => ¬ side f)

include sphere cut in
theorem colourable (a02 a13 : (A).Coloring Color) (b02 b13 : (B).Coloring Color)
    (aDiagonal02 : a02 (leftPoint 0) ≠ a02 (leftPoint 2))
    (aDiagonal13 : a13 (leftPoint 1) ≠ a13 (leftPoint 3))
    (bDiagonal02 : b02 (rightPoint 0) ≠ b02 (rightPoint 2))
    (bDiagonal13 : b13 (rightPoint 1) ≠ b13 (rightPoint 3)) : G.Colorable 4 := by
  have separates := FourCycleNativeDisk.graph_cut rotation C side cut
  have reversed := FourCycleNativeDegreeSum.reverseCut rotation C side cut
  have leftClosed := FourCycleShoreTraceClosure.closed rotation sphere C side cut
  have rightClosed := FourCycleShoreTraceClosure.closed rotation sphere C _ reversed
  have cycle : FourCycleJointColouring.BoundaryCycle G C := by
    exact ⟨C.map_adj_iff.mpr (by decide),C.map_adj_iff.mpr (by decide),
      C.map_adj_iff.mpr (by decide),C.map_adj_iff.mpr (by decide)⟩
  have rightEq : R = CycleFaceShores.right rotation p side := by
    ext v
    simp only [CycleFaceShores.left,CycleFaceShores.right]
  have cover : L ∪ R = Finset.univ := by
    rw [rightEq]
    exact CycleFaceShores.cover rotation sphere p side
  have noCross {u v : V} (ul : u ∈ L) (ur : u ∉ R) (vr : v ∈ R) (vl : v ∉ L) :
      ¬ G.Adj u v := by
    rw [rightEq] at ur vr
    exact CycleFaceShores.no_cross rotation sphere p side separates ul ur vr vl
  have intersection : L ∩ R = CycleFaceShores.rim p := by
    rw [rightEq]
    exact CycleFaceShores.intersection rotation sphere p side separates
  have shared (v : V) (left : v ∈ L) (right : v ∈ R) : ∃ i, C i = v := by
    have member : v ∈ CycleFaceShores.rim p := by
      rw [← intersection]
      exact Finset.mem_inter.mpr ⟨left,right⟩
    rw [InducedFourCycleShores.rim] at member
    obtain ⟨i,_,same⟩ := Finset.mem_image.mp member
    exact ⟨i,same⟩
  obtain ⟨_,_,whole,_⟩ := FourCycleShoreReconstruction.reconstruct G Finset.univ (L) (R)
    (Finset.subset_univ _) (Finset.subset_univ _) cover (@noCross) C
    (FourCycleOrderedFillings.on_left rotation C side)
    (FourCycleOrderedFillings.on_left rotation C (fun f => ¬ side f)) shared
    leftClosed rightClosed cycle a02 a13 b02 b13 aDiagonal02 aDiagonal13 bDiagonal02 bDiagonal13
  let full : G.Coloring Color := .mk
    (fun v => whole ⟨v,Finset.mem_univ v⟩) (fun edge => whole.valid edge)
  exact ⟨G.recolorOfEmbedding
    (Fintype.equivFinOfCardEq (by decide : Fintype.card Color = 4)).toEmbedding full⟩

end
end FourColor.FourCycleGeometricGluing
