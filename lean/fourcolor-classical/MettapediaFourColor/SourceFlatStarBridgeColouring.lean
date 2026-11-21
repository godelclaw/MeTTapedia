import MettapediaFourColor.SourceBridgePartition
import MettapediaFourColor.SourceFlatStarRegion

/-!
# An induced bridge closes an eleven-deficit flat-star source region

The actual bridge shores have total edge deficit twelve. The shore
containing the all-six star has deficit at least nine unless the source
already colours. The other shore therefore has deficit three and is a
singleton. The retained star shore is tight at nine and reconstructs a
complete source colouring through the shared peeling law.
-/
namespace FourColor.SourceFlatStarBridgeColouring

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
  (side : V → Prop) (many : 10 ≤ Nat.card {v // side v})
  (opposite : 7 ≤ Nat.card {v // ¬ side v})
  (tight : Nat.card (G.induce {v | side v}).edgeSet + 11 = 3 * Nat.card {v // side v})
  (few : (Finset.univ.filter (fun v => side v ∧ G.degree v = 5)).card ≤ 5)
  (root : V) (six : G.degree root = 6)
  (starSix : ∀ v, G.Adj root v → G.degree v = 6)

include sphere degrees many opposite tight few six starSix in
private theorem of_shores (a b : V → Prop)
    (aSubset : ∀ x, a x → side x) (bSubset : ∀ x, b x → side x)
    (aConnected : (G.induce {x | a x}).Connected)
    (aExterior : (G.induce {x | ¬ a x}).Connected)
    (bExterior : (G.induce {x | ¬ b x}).Connected)
    (bNonempty : Nonempty {x // b x})
    (vertices : Nat.card {x // a x} + Nat.card {x // b x} = Nat.card {x // side x})
    (edges : Nat.card (G.induce {x | a x}).edgeSet +
      Nat.card (G.induce {x | b x}).edgeSet + 1 = Nat.card (G.induce {x | side x}).edgeSet)
    (within : a root) (star : ∀ x, G.Adj root x → a x) : G.Colorable 4 := by
  have fullDegree := G.degree_induce_of_neighborSet_subset (v := ⟨root,within⟩) star
  have marked := SourceRegionMarkedSix.degree_pentagon_budget G a root within six starSix
  change (G.induce {x | a x}).degree ⟨root,within⟩ +
    (Finset.univ.filter (fun x => a x ∧ G.degree x = 5)).card + 1 ≤
      Nat.card {x // a x} at marked
  have large : 7 ≤ Nat.card {x // a x} := by
    have actual : (G.induce {x | a x}).degree ⟨root,within⟩ = 6 := fullDegree.trans six
    omega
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
  have aTight : Nat.card (G.induce {x | a x}).edgeSet + 9 = 3 * Nat.card {x // a x} := by
    omega
  have bTight : Nat.card (G.induce {x | b x}).edgeSet + 3 = 3 * Nat.card {x // b x} := by
    omega
  have singleton : Nat.card {x // b x} = 1 := by
    by_cases big : 4 ≤ Nat.card {x // b x}
    · have sparse :=
        SourceRegionStrictDensity.bound rotation sphere degrees b bExterior big outsideB
      omega
    let : Nonempty {x // b x} := bNonempty
    have positive : 0 < Nat.card {x // b x} := Nat.card_pos
    let H := G.induce {x | b x}
    have bound := H.card_edgeFinset_le_card_choose_two
    rw [SimpleGraph.edgeFinset_card] at bound
    have vCount : Fintype.card ({x | b x} : Set V) = Nat.card {x // b x} := by
      rw [← Nat.card_eq_fintype_card]
      exact Nat.card_congr (Equiv.refl _)
    have eCount : Fintype.card H.edgeSet = Nat.card (G.induce {x | b x}).edgeSet := by
      rw [← Nat.card_eq_fintype_card]
    rw [vCount,eCount] at bound
    interval_cases count : Nat.card {x // b x} <;>
      norm_num only [count,Nat.choose_two_right] at bound <;> omega
  have fewA : (Finset.univ.filter (fun x => a x ∧ G.degree x = 5)).card ≤ 5 := by
    apply (Finset.card_le_card (show Finset.univ.filter (fun x => a x ∧ G.degree x = 5) ⊆
      Finset.univ.filter (fun x => side x ∧ G.degree x = 5) from ?_)).trans few
    intro x member
    obtain ⟨atA,five⟩ := (Finset.mem_filter.mp member).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,aSubset x atA,five⟩
  exact SourceFlatStarRegion.at_nine rotation sphere degrees a aConnected aExterior outsideA root
    within six star starSix (by omega) aTight fewA

variable (inside : (G.induce {x | side x}).Connected)
  (outside : (G.induce {x | ¬ side x}).Connected)
  (within : side root) (starInside : ∀ x, G.Adj root x → side x)

include sphere degrees many opposite tight few six starSix inside outside within starInside in
theorem colourable (edge : (G.induce {x | side x}).edgeSet)
    (bridge : (G.induce {x | side x}).IsBridge edge.val) : G.Colorable 4 := by
  rcases edge with ⟨e,member⟩
  revert member bridge
  refine Sym2.inductionOn e ?_
  intro u v member bridge
  have adjacent : G.Adj u.val v.val := member
  have aConnected := SourceBridgePartition.first_connected (G := G) side u v
  have bConnected := SourceBridgePartition.second_connected (G := G) side u v inside bridge
  have exterior := SourceBridgePartition.exteriors side u v rotation sphere inside outside
    adjacent bridge
  have vertices := SourceBridgePartition.vertex_count (G := G) side u v
  have edges := SourceBridgePartition.edge_count (G := G) side u v adjacent bridge
  rcases SourceBridgePartition.star_shores side u v rotation sphere adjacent bridge root within
      starInside with first | second
  · exact of_shores rotation sphere degrees side many opposite tight few root six starSix
      (SourceBridgePartition.first (G := G) side u v)
      (SourceBridgePartition.second (G := G) side u v)
      (SourceBridgePartition.first_subset (G := G) side u v)
      (SourceBridgePartition.second_subset (G := G) side u v) aConnected exterior.1 exterior.2
      ⟨⟨v.val,SourceBridgePartition.at_second (G := G) side u v bridge⟩⟩ vertices edges
      first.1 first.2
  · exact of_shores rotation sphere degrees side many opposite tight few root six starSix
      (SourceBridgePartition.second (G := G) side u v)
      (SourceBridgePartition.first (G := G) side u v)
      (SourceBridgePartition.second_subset (G := G) side u v)
      (SourceBridgePartition.first_subset (G := G) side u v) bConnected exterior.2 exterior.1
      ⟨⟨u.val,SourceBridgePartition.at_first (G := G) side u v⟩⟩ (by omega) (by omega)
      second.1 second.2

end
end FourColor.SourceFlatStarBridgeColouring
