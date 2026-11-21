import MettapediaFourColor.SourceFaceFrontier

/-!
# A nonbranching source frontier joins each selected facial star

If two selected face components met one original vertex, each component
would supply a different outgoing exit there. Unique source exits rule
this out. Thus all selected faces incident to one actual original vertex
are connected through selected dual edges. No global contour is assumed.
-/
namespace FourColor.SourceFaceStarConnectivity

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation)
  (faces : Finset (OrbitFace rotation.toRotationSystem))

local notation "R" => rotation.toRotationSystem
local notation "H" => NativeTriangularDual.graph rotation sphere
local notation "J" => SimpleGraph.induce (faces : Set (OrbitFace R)) H

theorem reverse_adjacent (d : G.Dart) :
    (H).Adj (dartOrbitFace R d) (dartOrbitFace R d.symm) := ⟨d,rfl,rfl⟩

include sphere in
theorem exits_subset (region : Finset (OrbitFace R)) (subset : region ⊆ faces)
    (closed : ∀ f ∈ region, ∀ g ∈ faces, (H).Adj f g → g ∈ region) :
    SourceFaceFrontier.exits rotation region ⊆ SourceFaceFrontier.exits rotation faces := by
  intro d member
  obtain ⟨first,second⟩ := (Finset.mem_filter.mp member).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,subset first,?_⟩
  intro other
  exact second (closed _ first _ other (reverse_adjacent rotation sphere d))

include sphere in
theorem supplied
    (unique : Set.InjOn (fun d : G.Dart => d.fst) (SourceFaceFrontier.exits rotation faces))
    (d e : G.Dart) (same : d.fst = e.fst)
    (first : dartOrbitFace R d ∈ faces) (second : dartOrbitFace R e ∈ faces) :
    (J).Reachable ⟨dartOrbitFace R d,first⟩ ⟨dartOrbitFace R e,second⟩ := by
  let root : {f : OrbitFace R // f ∈ faces} := ⟨dartOrbitFace R d,first⟩
  let region : Finset (OrbitFace R) := faces.filter (fun f =>
    ∃ member : f ∈ faces, (J).Reachable root ⟨f,member⟩)
  have rootInside : dartOrbitFace R d ∈ region :=
    Finset.mem_filter.mpr ⟨first,⟨first,.rfl⟩⟩
  have closed : ∀ f ∈ region, ∀ g ∈ faces, (H).Adj f g → g ∈ region := by
    intro f selected g member edge
    obtain ⟨kept,reachable⟩ := (Finset.mem_filter.mp selected).2
    have adjacent : (J).Adj ⟨f,kept⟩ ⟨g,member⟩ := edge
    exact Finset.mem_filter.mpr ⟨member,⟨member,reachable.trans adjacent.reachable⟩⟩
  by_contra apart
  have targetOutside : dartOrbitFace R e ∉ region := by
    intro member
    obtain ⟨_,reachable⟩ := (Finset.mem_filter.mp member).2
    exact apart reachable
  have left := SourceFaceFrontier.mixed_mem rotation sphere region d.fst
    ⟨d,rfl,rootInside⟩ ⟨e,same.symm,targetOutside⟩
  have targetInside : dartOrbitFace R e ∈ faces \ region :=
    Finset.mem_sdiff.mpr ⟨second,targetOutside⟩
  have rootOutside : dartOrbitFace R d ∉ faces \ region := fun member =>
    (Finset.mem_sdiff.mp member).2 rootInside
  have right := SourceFaceFrontier.mixed_mem rotation sphere (faces \ region) d.fst
    ⟨e,same.symm,targetInside⟩ ⟨d,rfl,rootOutside⟩
  have complementClosed : ∀ f ∈ faces \ region, ∀ g ∈ faces, (H).Adj f g →
      g ∈ faces \ region := by
    intro f member g kept edge
    refine Finset.mem_sdiff.mpr ⟨kept,?_⟩
    intro inside
    exact (Finset.mem_sdiff.mp member).2
      (closed g inside f (Finset.mem_sdiff.mp member).1 edge.symm)
  obtain ⟨a,exitA,atA⟩ := Finset.mem_image.mp left
  obtain ⟨b,exitB,atB⟩ := Finset.mem_image.mp right
  have firstGlobal := exits_subset rotation sphere faces region
    (Finset.filter_subset _ _) closed exitA
  have secondGlobal := exits_subset rotation sphere faces (faces \ region)
    Finset.sdiff_subset complementClosed exitB
  have equal := unique firstGlobal secondGlobal (atA.trans atB.symm)
  have positive := (Finset.mem_filter.mp exitA).2.1
  have negative := (Finset.mem_sdiff.mp (Finset.mem_filter.mp exitB).2.1).2
  exact negative (equal ▸ positive)

end
end FourColor.SourceFaceStarConnectivity
