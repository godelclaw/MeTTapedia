import MettapediaFourColor.FiveCyclePairFillings
import MettapediaFourColor.BirkhoffFiveJointColouring

/-!
# Complete reconstruction across an actual induced pentagon

Both source-induced shores supply their actual cones and five paired-port
fillings. Complete colourings of those twelve specified smaller maps supply
the Birkhoff contracts, with the whole Kempe-closed boundary relations.
The selected complete shore fields agree on all five shared source vertices
and reconstruct a complete source colouring. Recursive admission and
colourability of the specified children are explicit remaining obligations.

The boundary compatibility argument reuses Gonthier's Birkhoff proof through
Emery's Lean port; the cap geometry and witness transport are supplied here.
-/
namespace FourColor.FiveCycleNativeReconstruction

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open EulerianSphere KempeBoundarySplit

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)
  (C : cycleGraph 5 ↪g G) (side : OrbitFace rotation.toRotationSystem → Prop)
  (cut : NativeFaceSideRotation.Cut rotation.toRotationSystem side (FiveCycleNativeDisk.cut C))
  (reverse : NativeFaceSideRotation.Cut rotation.toRotationSystem (fun f => ¬ side f)
    (FiveCycleNativeDisk.cut C)) (low : ∀ v, 5 ≤ G.degree v)

local notation "left" => CycleFaceShores.left rotation (InducedFiveCycleShores.walk C) side
local notation "right" => CycleFaceShores.left rotation (InducedFiveCycleShores.walk C)
  (fun f => ¬ side f)
local notation "leftPoint" => FiveCycleOrderedInterface.point rotation C side
local notation "rightPoint" => FiveCycleOrderedInterface.point rotation C (fun f => ¬ side f)

local instance {U : Type} [DecidableEq U] (p : U → Prop) : DecidableEq {u // p u} :=
  Subtype.instDecidableEq

private theorem right_shore_eq :
    CycleFaceShores.right rotation (InducedFiveCycleShores.walk C) side = right := by
  apply Finset.ext
  intro v
  simp only [CycleFaceShores.right,CycleFaceShores.left,Finset.mem_filter]

include sphere cut in
theorem glue
    (a : (G.induce (left : Set V)).Coloring Color)
    (b : (G.induce (right : Set V)).Coloring Color)
    (compatible : ∀ i, a (leftPoint i) = b (rightPoint i)) :
    ∃ a : (G.induce (left : Set V)).Coloring Color,
      ∃ b : (G.induce (right : Set V)).Coloring Color,
        ∃ whole : G.Coloring Color,
          (∀ v (h : v ∈ left), whole v = a ⟨v,h⟩) ∧
          (∀ v (h : v ∈ right), whole v = b ⟨v,h⟩) := by
  have agrees (v : V) (hl : v ∈ left) (hr : v ∈ right) : a ⟨v,hl⟩ = b ⟨v,hr⟩ := by
    have member : v ∈ left ∩ right := Finset.mem_inter.mpr ⟨hl,hr⟩
    have shared := CycleFaceShores.intersection rotation sphere (InducedFiveCycleShores.walk C)
      side (FiveCycleNativeDisk.graph_cut rotation C side cut)
    rw [right_shore_eq,InducedFiveCycleShores.rim] at shared
    rw [shared] at member
    obtain ⟨i,_,same⟩ := Finset.mem_image.mp member
    subst v
    exact compatible i
  have covered (v : V) : v ∈ left ∨ v ∈ right := by
    have cover := CycleFaceShores.cover rotation sphere (InducedFiveCycleShores.walk C) side
    rw [right_shore_eq] at cover
    rw [← Finset.mem_union,cover]
    exact Finset.mem_univ v
  let field (v : V) : Color :=
    if hl : v ∈ left then a ⟨v,hl⟩ else b ⟨v,(covered v).resolve_left hl⟩
  have atLeft (v : V) (hl : v ∈ left) : field v = a ⟨v,hl⟩ := by simp [field,hl]
  have atRight (v : V) (hr : v ∈ right) : field v = b ⟨v,hr⟩ := by
    by_cases hl : v ∈ left
    · rw [atLeft v hl]
      exact agrees v hl hr
    · simp [field,hl]
  have cross {u v : V} (ul : u ∈ left) (ur : u ∉ right)
      (vr : v ∈ right) (vl : v ∉ left) : ¬ G.Adj u v := by
    have separate := CycleFaceShores.no_cross rotation sphere (InducedFiveCycleShores.walk C)
      side (FiveCycleNativeDisk.graph_cut rotation C side cut) (u := u) (v := v) ul
    rw [right_shore_eq] at separate
    exact separate ur vr vl
  have valid {u v : V} (edge : G.Adj u v) : field u ≠ field v := by
    by_cases ul : u ∈ left
    · by_cases vl : v ∈ left
      · rw [atLeft u ul,atLeft v vl]
        exact a.valid edge
      · have vr := (covered v).resolve_left vl
        have ur : u ∈ right := by
          by_contra outside
          exact cross ul outside vr vl edge
        rw [atRight u ur,atRight v vr]
        exact b.valid edge
    · have ur := (covered u).resolve_left ul
      have vr : v ∈ right := by
        by_contra outside
        exact cross ((covered v).resolve_right outside) outside ur ul edge.symm
      rw [atRight u ur,atRight v vr]
      exact b.valid edge
  exact ⟨a,b,SimpleGraph.Coloring.mk field valid,atLeft,atRight⟩


theorem reconstruct
    (aCone : (FiveCycleNativeCone.graph rotation C side cut).Coloring Color)
    (aPairs : ∀ i : Fin 5, (rotationPrimalGraph
      (FiveCyclePairFillings.map rotation sphere C side cut low i)).Coloring Color)
    (bCone : (FiveCycleNativeCone.graph rotation C (fun f => ¬ side f) reverse).Coloring Color)
    (bPairs : ∀ i : Fin 5, (rotationPrimalGraph
      (FiveCyclePairFillings.map rotation sphere C (fun f => ¬ side f) reverse low i)).Coloring
        Color) :
    ∃ a : (G.induce (left : Set V)).Coloring Color,
      ∃ b : (G.induce (right : Set V)).Coloring Color,
        ∃ whole : G.Coloring Color,
          (∀ v (h : v ∈ left), whole v = a ⟨v,h⟩) ∧
          (∀ v (h : v ∈ right), whole v = b ⟨v,h⟩) := by
  have step (i : Fin 5) : G.Adj (C i) (C (i + 1)) :=
    C.map_adj_iff.mpr (by fin_cases i <;> decide)
  obtain ⟨a,b,compatible⟩ := BirkhoffFiveJointColouring.compatible
    (G.induce (left : Set V)) (leftPoint) (G.induce (right : Set V)) (rightPoint)
    (FiveCycleOrderedInterface.closed rotation sphere C side cut)
    (FiveCycleOrderedInterface.closed rotation sphere C (fun f => ¬ side f) reverse)
    step step
    (FiveCycleNativeCone.shoreColouring rotation sphere C side cut aCone)
    (aCone (NativeDiskCone.apex (FiveCycleNativeDisk.raw rotation C side cut)))
    (FiveCycleOrderedInterface.cone_avoids_apex rotation sphere C side cut aCone)
    (fun i => FiveCyclePairFillings.sourceColour rotation sphere C side cut low i (aPairs i))
    (fun i => FiveCyclePairFillings.pair_equal rotation sphere C side cut low i (aPairs i))
    (FiveCycleNativeCone.shoreColouring rotation sphere C (fun f => ¬ side f) reverse bCone)
    (bCone (NativeDiskCone.apex (FiveCycleNativeDisk.raw rotation C _ reverse)))
    (FiveCycleOrderedInterface.cone_avoids_apex rotation sphere C _ reverse bCone)
    (fun i => FiveCyclePairFillings.sourceColour rotation sphere C _ reverse low i (bPairs i))
    (fun i => FiveCyclePairFillings.pair_equal rotation sphere C _ reverse low i (bPairs i))
  exact glue rotation sphere C side cut a b compatible

end
end FourColor.FiveCycleNativeReconstruction
