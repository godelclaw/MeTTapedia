import MettapediaFourColor.SourceBridgePartition
import MettapediaFourColor.SourceTenPentagonColouring

/-!
# An actual induced bridge colours a large bounded-curvature source region

Choose the larger of its two actual shores. Its deficit is at least nine
unless the original source already colours. The opposite shore has
deficit at most four and is a singleton. Removing that singleton leaves
at least twenty vertices, at most five pentagons and deficit at most ten,
so the established complete-source reconstruction applies.
-/
namespace FourColor.SourceBridgeRegionColouring

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation)
  (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)
  (side : V → Prop) (many : 21 ≤ Nat.card {v // side v})
  (opposite : 7 ≤ Nat.card {v // ¬ side v})
  (budget : 3 * Nat.card {v // side v} ≤ Nat.card (G.induce {v | side v}).edgeSet + 12)
  (few : (Finset.univ.filter (fun v => side v ∧ G.degree v = 5)).card ≤ 5)

include sphere degrees many opposite budget few in
private theorem of_shores (a b : V → Prop)
    (aSubset : ∀ x, a x → side x) (bSubset : ∀ x, b x → side x)
    (aExterior : (G.induce {x | ¬ a x}).Connected)
    (bExterior : (G.induce {x | ¬ b x}).Connected)
    (bNonempty : Nonempty {x // b x})
    (vertices : Nat.card {x // a x} + Nat.card {x // b x} = Nat.card {x // side x})
    (edges : Nat.card (G.induce {x | a x}).edgeSet +
      Nat.card (G.induce {x | b x}).edgeSet + 1 = Nat.card (G.induce {x | side x}).edgeSet)
    (large : 7 ≤ Nat.card {x // a x}) : G.Colorable 4 := by
  have outsideA : 7 ≤ Nat.card {x // ¬ a x} := by
    let embed : {x // ¬ side x} → {x // ¬ a x} := fun x =>
      ⟨x.val,fun member => x.property (aSubset x.val member)⟩
    have injective : Function.Injective embed := by
      intro x y same
      exact Subtype.ext (congrArg (fun x : {x // ¬ a x} => x.val) same)
    exact opposite.trans (Nat.card_le_card_of_injective embed injective)
  have outsideB : 4 ≤ Nat.card {x // ¬ b x} := by
    let embed : {x // ¬ side x} → {x // ¬ b x} := fun x =>
      ⟨x.val,fun member => x.property (bSubset x.val member)⟩
    have injective : Function.Injective embed := by
      intro x y same
      exact Subtype.ext (congrArg (fun x : {x // ¬ b x} => x.val) same)
    exact (show 4 ≤ Nat.card {x // ¬ side x} from by omega).trans
      (Nat.card_le_card_of_injective embed injective)
  rcases SourceConnectedExteriorDensity.colourable_or_bound rotation sphere degrees a aExterior
      large outsideA with solved | aSparse
  · exact solved
  have bSparse := SourceRegionComponentSlack.positive_deficit G rotation sphere degrees b
    bExterior bNonempty outsideB
  have singleton := SourceCurvatureRegionConnected.singleton rotation sphere degrees b bExterior
    bNonempty outsideB (by omega)
  have fewA : (Finset.univ.filter (fun x => a x ∧ G.degree x = 5)).card ≤ 5 := by
    apply (Finset.card_le_card (show Finset.univ.filter (fun x => a x ∧ G.degree x = 5) ⊆
      Finset.univ.filter (fun x => side x ∧ G.degree x = 5) from ?_)).trans few
    intro x member
    obtain ⟨atA,five⟩ := (Finset.mem_filter.mp member).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,aSubset x atA,five⟩
  exact SourceTenPentagonColouring.colourable rotation sphere degrees a aExterior (by omega)
    outsideA (by omega) fewA

variable (inside : (G.induce {x | side x}).Connected)
  (outside : (G.induce {x | ¬ side x}).Connected)

include sphere degrees many opposite budget few inside outside in
theorem colourable (edge : (G.induce {x | side x}).edgeSet)
    (bridge : (G.induce {x | side x}).IsBridge edge.val) : G.Colorable 4 := by
  rcases edge with ⟨e,member⟩
  revert member bridge
  refine Sym2.inductionOn e ?_
  intro u v member bridge
  have adjacent : G.Adj u.val v.val := member
  have exterior := SourceBridgePartition.exteriors side u v rotation sphere inside outside
    adjacent bridge
  have vertices := SourceBridgePartition.vertex_count (G := G) side u v
  have edges := SourceBridgePartition.edge_count (G := G) side u v adjacent bridge
  let a := SourceBridgePartition.first (G := G) side u v
  let b := SourceBridgePartition.second (G := G) side u v
  change Nat.card {x // a x} + Nat.card {x // b x} = Nat.card {x // side x} at vertices
  change Nat.card (G.induce {x | a x}).edgeSet + Nat.card (G.induce {x | b x}).edgeSet + 1 =
    Nat.card (G.induce {x | side x}).edgeSet at edges
  by_cases large : 7 ≤ Nat.card {x // a x}
  · exact of_shores rotation sphere degrees side many opposite budget few a b
      (SourceBridgePartition.first_subset (G := G) side u v)
      (SourceBridgePartition.second_subset (G := G) side u v) exterior.1 exterior.2
      ⟨⟨v.val,SourceBridgePartition.at_second (G := G) side u v bridge⟩⟩ vertices edges large
  · exact of_shores rotation sphere degrees side many opposite budget few b a
      (SourceBridgePartition.second_subset (G := G) side u v)
      (SourceBridgePartition.first_subset (G := G) side u v) exterior.2 exterior.1
      ⟨⟨u.val,SourceBridgePartition.at_first (G := G) side u v⟩⟩ (by omega) (by omega) (by omega)

end
end FourColor.SourceBridgeRegionColouring
