import Mettapedia.GraphTheory.FourColor.GoertzelV24FacialSquareReduction
import Mettapedia.GraphTheory.FourColor.GoertzelV24SquareSeamFiber

/-!
# Reconstruction from a smoothed facial square

Every Tait colouring of either valid planar smoothing lifts to a Tait
colouring of the original rotation system. The two new seam edges determine
the four outer colours jointly; the existing square-fibre lemma supplies the
four internal colours. All retained darts read back the specified smaller
colouring. No Kempe search or exterior recolouring is needed for this step.

The geometric validity hypotheses are explicit. This module does not assert
that a suitable square occurs, or that either smoothing preserves a chosen
planar induction class.
-/

namespace Mettapedia.GraphTheory.FourColor
namespace GoertzelV24FacialSquareReconstruction

open GoertzelV24DeletedRegionRotationSplice
open GoertzelV24OrderedCutRotationSplice
open GoertzelV24RetainedVertexRotationSplice
open GoertzelV24RotationCutDartDecomposition
open GoertzelV24RotationSpliceConstructor
open RotationSystem.FacialSquareData

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

set_option maxHeartbeats 4000000

noncomputable section

variable (RS : RotationSystem V E) (Q : @RotationSystem.FacialSquareData V E)
  (hQ : Q.WellFormed RS) (hdist : Q.LocalEdgesDistinct)
  (side : SquareReductionSide) (hroot : Q.RootRetained RS)
  (hseam : Q.SeamEndpointsDistinct RS hQ hdist side)

local notation "R" => Q.reductionRotationSystem RS hQ hdist side hroot hseam

include hdist in
/-- An outer edge is distinct from each internal square edge. -/
theorem outer_not_square (i : Fin 4) : Q.outerEdgeAt i ∉ Q.squareEdges := by
  classical
  rw [Q.squareEdges_eq_image]
  intro hm
  obtain ⟨node, hnode, heq⟩ := Finset.mem_image.mp hm
  have hhigh : 4 ≤ node.val := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hnode
    rcases hnode with rfl | rfl | rfl | rfl <;> decide
  have hn := hdist (heq.trans (Q.outerEdgeAt_eq_lineEdge i))
  have hv := congrArg Fin.val hn
  change node.val = i.val at hv
  omega

include hQ in
/-- Neither endpoint of an internal square edge survives the deletion. -/
theorem retained_not_square {dart : RS.D}
    (hkeep : deletedRegionKeep Q.deletedCorners (RS.vertOf dart)) :
    RS.edgeOf dart ∉ Q.squareEdges := by
  classical
  rw [Q.squareEdges_eq_image]
  intro hm
  obtain ⟨node, hnode, heq⟩ := Finset.mem_image.mp hm
  have hhigh : 4 ≤ node.val := by
    fin_cases node <;> simp_all
  obtain ⟨i, j, hij, hi, hj⟩ :
      ∃ i j : Fin 4, i ≠ j ∧ node ∈ cornerNodes i ∧ node ∈ cornerNodes j := by
    fin_cases node <;> simp_all <;>
      first
      | exact ⟨0, 1, by decide, by decide, by decide⟩
      | exact ⟨1, 2, by decide, by decide, by decide⟩
      | exact ⟨2, 3, by decide, by decide, by decide⟩
      | exact ⟨3, 0, by decide, by decide, by decide⟩
  have hmem : RS.vertOf dart ∈ RS.endpoints (Q.lineEdge node) := by
    rw [heq]
    exact RS.mem_endpoints_iff.mpr ⟨dart, RS.mem_dartsOn.mpr rfl, rfl⟩
  rw [Q.endpoints_lineEdge_eq_pair RS hQ hij hi hj] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h
  · apply hkeep
    rw [h]
    exact Q.cornerAt_mem_deletedCorners i
  · apply hkeep
    rw [h]
    exact Q.cornerAt_mem_deletedCorners j

/-- Pull back the smaller colours away from the square; its temporary internal
colours are irrelevant to the boundary observation. -/
def outsideColour (D : (R).EdgeColoring Color) : E → Color :=
  Q.liftColorFunction RS hQ hdist side hroot hseam D (fun _ => 0)

theorem lift_agrees_outside (D : (R).EdgeColoring Color) (fibre : E → Color)
    {edge : E} (he : edge ∉ Q.squareEdges) :
    Q.liftColorFunction RS hQ hdist side hroot hseam D fibre edge =
      outsideColour RS Q hQ hdist side hroot hseam D edge := by
  simp only [outsideColour, RotationSystem.FacialSquareData.liftColorFunction,
    dite_eq_right he]

theorem outsideColour_retained (D : (R).EdgeColoring Color) {dart : RS.D}
    (hkeep : deletedRegionKeep Q.deletedCorners (RS.vertOf dart)) :
    outsideColour RS Q hQ hdist side hroot hseam D (RS.edgeOf dart) =
      D (Q.reductionEdgeOfDart RS hQ hdist side hroot hseam dart hkeep) :=
  Q.liftColorFunction_apply RS hQ hdist side hroot hseam D _ hkeep
    (retained_not_square RS Q hQ hkeep)

/-- The two old outer edges joined into one new edge receive the same colour.
This equality follows from the actual rewired involution. -/
theorem outsideColour_seam (D : (R).EdgeColoring Color) (step : Fin 2) :
    outsideColour RS Q hQ hdist side hroot hseam D (Q.leftCrossingAt side step) =
      outsideColour RS Q hQ hdist side hroot hseam D
        (Q.rightCrossingAt side step) := by
  let l := orderedBoundaryDart RS (deletedRegionKeep Q.deletedCorners)
    (Q.leftCrossingAt side) (Q.leftCrosses RS hQ hdist side) step
  let r := orderedBoundaryDart RS (deletedRegionKeep Q.deletedCorners)
    (Q.rightCrossingAt side) (Q.rightCrosses RS hQ hdist side) step
  have hlEdge : RS.edgeOf l.1.1.1 = Q.leftCrossingAt side step :=
    orderedBoundaryDart_edgeOf _ _ _ _ _
  have hrEdge : RS.edgeOf r.1.1.1 = Q.rightCrossingAt side step :=
    orderedBoundaryDart_edgeOf _ _ _ _ _
  have hl : Q.rewiredDartOf RS hQ hdist side l.1.1.1 l.1.1.2 =
      Sum.inr (Sum.inl l) := by
    apply matchedPartUnderlyingDart_injective RS _ _ _
      (Q.boundaryCover RS hQ hdist side) (Q.orderedCut_disjoint hdist side)
    exact Q.matchedPartUnderlyingDart_rewiredDartOf RS hQ hdist side _ _
  have hr : Q.rewiredDartOf RS hQ hdist side r.1.1.1 r.1.1.2 =
      Sum.inr (Sum.inr r) := by
    apply matchedPartUnderlyingDart_injective RS _ _ _
      (Q.boundaryCover RS hQ hdist side) (Q.orderedCut_disjoint hdist side)
    exact Q.matchedPartUnderlyingDart_rewiredDartOf RS hQ hdist side _ _
  have halpha : (Q.reductionDartSystem RS hQ hdist side hroot hseam).alpha
      (Sum.inr (Sum.inl l)) = Sum.inr (Sum.inr r) := by
    change Sum.inr (Sum.inr (orderedCutSeamMatching RS _ _ _ _ _ _ _ l)) = _
    rw [orderedCutSeamMatching_apply]
  rw [← hlEdge, ← hrEdge,
    outsideColour_retained RS Q hQ hdist side hroot hseam D l.1.1.2,
    outsideColour_retained RS Q hQ hdist side hroot hseam D r.1.1.2]
  apply congrArg D
  unfold RotationSystem.FacialSquareData.reductionEdgeOfDart
  rw [hl, hr, ← halpha]
  exact (RewiredDartSystem.edgeOf_alpha _ _).symm

def boundary (D : (R).EdgeColoring Color) : SquareBoundaryWord :=
  Q.boundaryWord (outsideColour RS Q hQ hdist side hroot hseam D)

theorem boundary_apply (D : (R).EdgeColoring Color) (i : Fin 4) :
    boundary RS Q hQ hdist side hroot hseam D i =
      outsideColour RS Q hQ hdist side hroot hseam D (Q.outerEdgeAt i) := by
  fin_cases i <;> rfl

theorem boundary_nonzero (D : (R).EdgeColoring Color) (hD : (R).IsTaitEdgeColoring D) :
    (boundary RS Q hQ hdist side hroot hseam D).Nonzero := by
  have hn (i : Fin 4) : boundary RS Q hQ hdist side hroot hseam D i ≠ 0 := by
    rw [boundary_apply]
    obtain ⟨dart, he, hk⟩ := Q.exists_retained_dart RS hQ hdist
      (outer_not_square Q hdist i)
    rw [← he, outsideColour_retained RS Q hQ hdist side hroot hseam D hk]
    exact hD _
  exact ⟨hn 0, hn 1, hn 2, hn 3⟩

theorem boundary_pairEqual (D : (R).EdgeColoring Color) :
    let w := boundary RS Q hQ hdist side hroot hseam D
    (w 0 = w 1 ∧ w 2 = w 3) ∨ (w 1 = w 2 ∧ w 3 = w 0) := by
  have hs := outsideColour_seam RS Q hQ hdist side hroot hseam D
  fin_cases side
  · exact Or.inl ⟨hs 0, hs 1⟩
  · exact Or.inr ⟨hs 0, hs 1⟩

/-- Put the chosen four local colours on the four distinct square edges. -/
def fibreFunction (x : SquareInternalColoring) : E → Color := fun edge =>
  if edge = Q.wx then x 0 else if edge = Q.xy then x 1
  else if edge = Q.yz then x 2 else x 3

def chosenFibre (D : (R).EdgeColoring Color) (hD : (R).IsTaitEdgeColoring D) :
    SquareInternalColoring :=
  GoertzelV24SquareSeamFiber.seamFibre
    (boundary RS Q hQ hdist side hroot hseam D)
    (boundary_nonzero RS Q hQ hdist side hroot hseam D hD)
    (boundary_pairEqual RS Q hQ hdist side hroot hseam D)

def lift (D : (R).EdgeColoring Color) (hD : (R).IsTaitEdgeColoring D) : E → Color :=
  Q.liftColorFunction RS hQ hdist side hroot hseam D
    (fibreFunction Q (chosenFibre RS Q hQ hdist side hroot hseam D hD))

def localColour (w : SquareBoundaryWord) (x : SquareInternalColoring)
    (node : SquareLocalNode) : Color :=
  if hn : node.val < 4 then w ⟨node.val, hn⟩ else x ⟨node.val - 4, by omega⟩

theorem localColour_proper (w : SquareBoundaryWord) (x : SquareInternalColoring)
    (hx : IsSquareExtension w x) (i : Fin 4) (u v : SquareLocalNode)
    (hu : u ∈ cornerNodes i) (hv : v ∈ cornerNodes i) (hne : u ≠ v) :
    localColour w x u ≠ localColour w x v := by
  fin_cases i <;> fin_cases u <;> fin_cases v <;>
    simp_all [cornerNodes, localColour, IsSquareExtension, ProperColorTriple] <;> aesop

theorem localColour_nonzero (w : SquareBoundaryWord) (x : SquareInternalColoring)
    (hw : w.Nonzero) (hx : IsSquareExtension w x) (u : SquareLocalNode) :
    localColour w x u ≠ 0 := by
  fin_cases u <;> simp_all [localColour, SquareBoundaryWord.Nonzero,
    IsSquareExtension, ProperColorTriple]

theorem lift_lineEdge (D : (R).EdgeColoring Color) (hD : (R).IsTaitEdgeColoring D)
    (node : SquareLocalNode) :
    lift RS Q hQ hdist side hroot hseam D hD (Q.lineEdge node) =
      localColour (boundary RS Q hQ hdist side hroot hseam D)
        (chosenFibre RS Q hQ hdist side hroot hseam D hD) node := by
  classical
  have hne (i j : SquareLocalNode) (hij : i ≠ j) : Q.lineEdge i ≠ Q.lineEdge j :=
    hdist.ne hij
  have hwxy : Q.wx ≠ Q.xy := by simpa [lineEdge] using hne 4 5 (by decide)
  have hwyz : Q.wx ≠ Q.yz := by simpa [lineEdge] using hne 4 6 (by decide)
  have hwzw : Q.wx ≠ Q.zw := by simpa [lineEdge] using hne 4 7 (by decide)
  have hxyz : Q.xy ≠ Q.yz := by simpa [lineEdge] using hne 5 6 (by decide)
  have hxzw : Q.xy ≠ Q.zw := by simpa [lineEdge] using hne 5 7 (by decide)
  have hyzw : Q.yz ≠ Q.zw := by simpa [lineEdge] using hne 6 7 (by decide)
  have houter := outer_not_square Q hdist
  fin_cases node
  all_goals first
    | exact (lift_agrees_outside RS Q hQ hdist side hroot hseam D _
        (houter 0)).trans (boundary_apply RS Q hQ hdist side hroot hseam D 0).symm
    | exact (lift_agrees_outside RS Q hQ hdist side hroot hseam D _
        (houter 1)).trans (boundary_apply RS Q hQ hdist side hroot hseam D 1).symm
    | exact (lift_agrees_outside RS Q hQ hdist side hroot hseam D _
        (houter 2)).trans (boundary_apply RS Q hQ hdist side hroot hseam D 2).symm
    | exact (lift_agrees_outside RS Q hQ hdist side hroot hseam D _
        (houter 3)).trans (boundary_apply RS Q hQ hdist side hroot hseam D 3).symm
    | skip
  all_goals
    simp [lift, RotationSystem.FacialSquareData.liftColorFunction,
      RotationSystem.FacialSquareData.squareEdges, lineEdge, fibreFunction, localColour,
      hwxy, hwyz, hwzw, hxyz, hxzw, hyzw, Ne.symm hwxy, Ne.symm hwyz,
      Ne.symm hwzw, Ne.symm hxyz, Ne.symm hxzw, Ne.symm hyzw]

theorem chosenFibre_extension (D : (R).EdgeColoring Color)
    (hD : (R).IsTaitEdgeColoring D) :
    IsSquareExtension (boundary RS Q hQ hdist side hroot hseam D)
      (chosenFibre RS Q hQ hdist side hroot hseam D hD) :=
  GoertzelV24SquareSeamFiber.isSquareExtension_seamFibre _ _ _

/-- Exact readback on every retained dart, including both sides of every seam. -/
theorem lift_retained (D : (R).EdgeColoring Color)
    (hD : (R).IsTaitEdgeColoring D) {dart : RS.D}
    (hkeep : deletedRegionKeep Q.deletedCorners (RS.vertOf dart)) :
    lift RS Q hQ hdist side hroot hseam D hD (RS.edgeOf dart) =
      D (Q.reductionEdgeOfDart RS hQ hdist side hroot hseam dart hkeep) :=
  Q.liftColorFunction_apply RS hQ hdist side hroot hseam D _ hkeep
    (retained_not_square RS Q hQ hkeep)

theorem rewired_vertex {dart : RS.D}
    (hkeep : deletedRegionKeep Q.deletedCorners (RS.vertOf dart)) :
    (R).vertOf (Q.rewiredDartOf RS hQ hdist side dart hkeep) =
      (⟨RS.vertOf dart, hkeep⟩ : RetainedVertex (deletedRegionKeep Q.deletedCorners)) := by
  apply Subtype.ext
  change RS.vertOf (matchedPartUnderlyingDart RS _ _ _
    (Q.rewiredDartOf RS hQ hdist side dart hkeep)) = RS.vertOf dart
  rw [Q.matchedPartUnderlyingDart_rewiredDartOf]

/-- Properness at retained vertices is inherited from the specified smaller
colouring; the dart equivalence preserves the complete old star. -/
theorem lift_retained_proper (D : (R).EdgeColoring Color)
    (hD : (R).IsTaitEdgeColoring D) {a b : RS.D}
    (ha : deletedRegionKeep Q.deletedCorners (RS.vertOf a))
    (hb : deletedRegionKeep Q.deletedCorners (RS.vertOf b))
    (hv : RS.vertOf a = RS.vertOf b) (hne : a ≠ b) :
    lift RS Q hQ hdist side hroot hseam D hD (RS.edgeOf a) ≠
      lift RS Q hQ hdist side hroot hseam D hD (RS.edgeOf b) := by
  rw [lift_retained RS Q hQ hdist side hroot hseam D hD ha,
    lift_retained RS Q hQ hdist side hroot hseam D hD hb]
  let da := Q.rewiredDartOf RS hQ hdist side a ha
  let db := Q.rewiredDartOf RS hQ hdist side b hb
  have hdv : (R).vertOf da = (R).vertOf db := by
    rw [rewired_vertex RS Q hQ hdist side hroot hseam ha,
      rewired_vertex RS Q hQ hdist side hroot hseam hb]
    exact Subtype.ext hv
  have hdne : da ≠ db := by
    intro h
    have he := congrArg (matchedPartUnderlyingDart RS _ _ _) h
    rw [Q.matchedPartUnderlyingDart_rewiredDartOf,
      Q.matchedPartUnderlyingDart_rewiredDartOf] at he
    exact hne he
  apply D.valid
  apply (R).edgeAdjacencyGraph_adj_iff.mpr
  refine ⟨?_, (R).vertOf da, ?_, ?_⟩
  · intro he
    apply hdne
    exact (R).edgeOf_injOn_dartsAt ((R).vertOf da)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdv.symm⟩) he
  · exact (R).mem_endpoints_iff.mpr ⟨da, (R).mem_dartsOn.mpr rfl, rfl⟩
  · exact (R).mem_endpoints_iff.mpr ⟨db, (R).mem_dartsOn.mpr rfl, hdv.symm⟩

/-- The complete pulled-back edge function is proper, both at the restored
corners and at every retained vertex. -/
theorem lift_proper (D : (R).EdgeColoring Color)
    (hD : (R).IsTaitEdgeColoring D) {e f : E}
    (hef : RS.edgeAdjacencyGraph.Adj e f) :
    lift RS Q hQ hdist side hroot hseam D hD e ≠
      lift RS Q hQ hdist side hroot hseam D hD f := by
  classical
  obtain ⟨hne, vertex, he, hf⟩ := RS.edgeAdjacencyGraph_adj_iff.mp hef
  by_cases hcorner : vertex ∈ Q.deletedCorners
  · obtain ⟨i, rfl⟩ : ∃ i : Fin 4, vertex = Q.cornerAt i := by
      simp only [deletedCorners, Finset.mem_insert, Finset.mem_singleton] at hcorner
      rcases hcorner with h | h | h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
      · exact ⟨3, h⟩
    have he' := RS.mem_endpoints_iff_mem_incidentEdges.mp he
    have hf' := RS.mem_endpoints_iff_mem_incidentEdges.mp hf
    rw [Q.incidentEdges_cornerAt RS hQ i] at he' hf'
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp he'
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hf'
    rw [lift_lineEdge, lift_lineEdge]
    exact localColour_proper _ _
      (chosenFibre_extension RS Q hQ hdist side hroot hseam D hD)
      i u v hu hv (fun h => hne (congrArg Q.lineEdge h))
  · obtain ⟨a, ha, hav⟩ := RS.mem_endpoints_iff.mp he
    obtain ⟨b, hb, hbv⟩ := RS.mem_endpoints_iff.mp hf
    have hae := RS.mem_dartsOn.mp ha
    have hbe := RS.mem_dartsOn.mp hb
    rw [← hae, ← hbe]
    apply lift_retained_proper RS Q hQ hdist side hroot hseam D hD
    · simpa [deletedRegionKeep, hav] using hcorner
    · simpa [deletedRegionKeep, hbv] using hcorner
    · exact hav.trans hbv.symm
    · intro h
      exact hne (hae.symm.trans ((congrArg RS.edgeOf h).trans hbe))

theorem lift_nonzero (D : (R).EdgeColoring Color)
    (hD : (R).IsTaitEdgeColoring D) (edge : E) :
    lift RS Q hQ hdist side hroot hseam D hD edge ≠ 0 := by
  classical
  by_cases hs : edge ∈ Q.squareEdges
  · rw [Q.squareEdges_eq_image] at hs
    obtain ⟨node, -, rfl⟩ := Finset.mem_image.mp hs
    rw [lift_lineEdge]
    exact localColour_nonzero _ _
      (boundary_nonzero RS Q hQ hdist side hroot hseam D hD)
      (chosenFibre_extension RS Q hQ hdist side hroot hseam D hD) node
  · obtain ⟨dart, he, hk⟩ := Q.exists_retained_dart RS hQ hdist hs
    rw [← he, lift_retained RS Q hQ hdist side hroot hseam D hD hk]
    exact hD _

/-- The reconstructed colouring of the actual original map. -/
def reconstruction (D : (R).EdgeColoring Color)
    (hD : (R).IsTaitEdgeColoring D) : RS.EdgeColoring Color :=
  SimpleGraph.Coloring.mk (lift RS Q hQ hdist side hroot hseam D hD)
    (fun {_e _f} he => lift_proper RS Q hQ hdist side hroot hseam D hD he)

theorem reconstruction_isTait (D : (R).EdgeColoring Color)
    (hD : (R).IsTaitEdgeColoring D) :
    RS.IsTaitEdgeColoring (reconstruction RS Q hQ hdist side hroot hseam D hD) :=
  lift_nonzero RS Q hQ hdist side hroot hseam D hD

/-- Every supplied smaller colouring is lifted, with its exact values retained
at every surviving dart. This does not choose a favourable induction input. -/
theorem every_smaller_input (D : (R).EdgeColoring Color)
    (hD : (R).IsTaitEdgeColoring D) :
    ∃ C : RS.EdgeColoring Color, RS.IsTaitEdgeColoring C ∧
      ∀ (dart : RS.D) (hk : deletedRegionKeep Q.deletedCorners (RS.vertOf dart)),
        C (RS.edgeOf dart) =
          D (Q.reductionEdgeOfDart RS hQ hdist side hroot hseam dart hk) :=
  ⟨reconstruction RS Q hQ hdist side hroot hseam D hD,
    reconstruction_isTait RS Q hQ hdist side hroot hseam D hD,
    fun _ hk => lift_retained RS Q hQ hdist side hroot hseam D hD hk⟩

include hQ in
/-- The literal smoothing removes exactly the four square corners. -/
theorem vertex_count :
    Fintype.card (RetainedVertex (deletedRegionKeep Q.deletedCorners)) =
      Fintype.card V - 4 := by
  classical
  have hremoved : Fintype.card {v // v ∈ Q.deletedCorners} = 4 := by
    rw [Fintype.card_of_subtype Q.deletedCorners (by intro; rfl)]
    exact hQ.1
  change Fintype.card {v // v ∉ Q.deletedCorners} = _
  rw [Fintype.card_subtype_compl, hremoved]

/-- The smoothing strictly decreases the ambient vertex count. -/
theorem strictly_smaller :
    Fintype.card (RetainedVertex (deletedRegionKeep Q.deletedCorners)) <
      Fintype.card V :=
  card_retainedVertex_lt _ Q.w (by
    simp [deletedRegionKeep, RotationSystem.FacialSquareData.deletedCorners])

end
end GoertzelV24FacialSquareReconstruction
end Mettapedia.GraphTheory.FourColor
