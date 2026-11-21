import MettapediaFourColor.SourceFacePacking

/-!
# Independent original neighbours occupy at most half a triangular star

Rotation sends each dart towards the independent set to a dart towards
its complement. Consecutive neighbours are joined by an actual source
triangle, so the two target classes are disjoint. This is uniform in
the source graph and does not assume a boundary order.
-/
namespace FourColor.SourceIndependentStar

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation) (selected : Finset V)

def towards (v : V) : Finset G.Dart :=
  Finset.univ.filter (fun d => d.fst = v ∧ d.snd ∈ selected)

local notation "R" => rotation.toRotationSystem

include sphere in
theorem bound (independent : ∀ u ∈ selected, ∀ w ∈ selected, ¬ G.Adj u w) (v : V) :
    2 * (towards (G := G) selected v).card ≤ G.degree v := by
  let good := towards (G := G) selected v
  let bad : Finset G.Dart := Finset.univ.filter (fun d => d.fst = v ∧ d.snd ∉ selected)
  have partition : good.card + bad.card = G.degree v := by
    have split := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter (fun d : G.Dart => d.fst = v)) (fun d => d.snd ∈ selected)
    simpa only [good,bad,towards,Finset.filter_filter,
      SimpleGraph.dart_fst_fiber_card_eq_degree] using split
  have nextBad (d : G.Dart) (inside : d.snd ∈ selected) : ((R).rho d).snd ∉ selected := by
    intro next
    have adjacent := EulerianFourStar.consecutive_neighbour_edge R (ofSimple rotation sphere) d
    rw [EulerianSimpleColouring.primal] at adjacent
    exact independent d.snd inside ((R).rho d).snd next adjacent
  let encode : ↥good → ↥bad := fun d => ⟨(R).rho d.val,by
    obtain ⟨source,inside⟩ := (Finset.mem_filter.mp d.property).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,((R).vert_rho d.val).trans source,
      nextBad d.val inside⟩⟩
  have injective : Function.Injective encode := by
    intro a b same
    apply Subtype.ext
    exact (R).rho.injective (congrArg (fun d : ↥bad => d.val) same)
  have count := Fintype.card_le_of_injective encode injective
  rw [Fintype.card_coe,Fintype.card_coe] at count
  change good.card ≤ bad.card at count
  change 2 * good.card ≤ G.degree v
  omega

end
end FourColor.SourceIndependentStar
