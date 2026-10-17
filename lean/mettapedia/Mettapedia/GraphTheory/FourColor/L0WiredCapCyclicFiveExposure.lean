import Mettapedia.GraphTheory.FourColor.L0WiredCapChordSplit
import Mettapedia.GraphTheory.FourColor.L0WiredCapBoundary
import Mettapedia.GraphTheory.FourColor.StructuralCutPlanarBondPatch
import Mettapedia.GraphTheory.FourColor.PartialCubicDartBoundaryCompletion
import Mettapedia.GraphTheory.FourColor.PartialCubicDartNormalForm

/-! # Spherical cyclic-five geometry exposes every cap port

An extra edge pairs two candidate ports. The five-cut lower bound leaves
every other candidate exposed. Short paths exclude the adjacent choices;
the remaining chords split the boundary into two facial orbits, contrary
to connected complementary-shore geometry. No internal-six assumption is
needed for this particular eleven-vertex trace.
-/
namespace Mettapedia.GraphTheory.FourColor.L0WiredCapCyclicFiveExposure

open Equiv Equiv.Perm _root_.SimpleGraph SimpleGraphDartRotation
open PartialCubicDartSeparation L0WiredCapTrace L0WiredCapPatch
open GoertzelV24RotationCutDartDecomposition GoertzelV24RetainedRegionBoundaryOrder
open GoertzelV24DeletedRegionRotationSplice GoertzelV24CanonicalHubCyclicity
open GoertzelV24CanonicalHubClosure GoertzelV24OrbitFaceCurvatureBulk
open GoertzelV24OrbitFaceTwoSided GoertzelV24OrderedCutFaceReturnProfile
open GoertzelV24BoundaryEssentialGluing OpenTangleMarkedFace
open GoertzelV24ComplementaryShoreBoundaryOrder GoertzelV24FaceDualConnectedness
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private theorem five_others : ∀ p q : Fin 7, p ≠ q →
    Fintype.card {r : Fin 7 // r ≠ p ∧ r ≠ q} = 5 := by
  simp only [Fintype.card_subtype]
  decide +kernel

def portCoordinate : Fin 7 ≃ Realization.Unpaired (P := diagram) :=
  Equiv.ofBijective (fun p => ⟨coordinates (.inr p),boundary_flip p⟩) ⟨by
    intro a b eq
    exact Sum.inr_injective (coordinates.injective (congrArg Subtype.val eq)),by
    intro d
    obtain ⟨x,hx⟩ := coordinates.surjective d.val
    cases x with
    | inl i =>
      have impossible := internal_flip i
      rw [hx,d.property] at impossible
      contradiction
    | inr p => exact ⟨p,Subtype.ext hx⟩⟩

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  (data : Data G) (root : G.Dart)
  (cubic : PhysicalForkCodeFaces.Cubic3 data.toRotationSystem)
  (closing : Closings data root)
  (injective : Function.Injective (vertex data root))
local instance exposureEdgeDecidableEq : DecidableEq G.edgeSet := Subtype.instDecidableEq

abbrev F := realization data root cubic closing
def port (p : Fin 7) : G.Dart := dart data root (coordinates (.inr p))

theorem inside_of_mate (p q : Fin 7) (mate : (port data root p).symm = port data root q) :
    (F data root cubic closing).imageSide (port data root p).snd := by
  refine ⟨(coordinates (.inr q)).1,?_⟩
  exact (dart_fst data root _).symm.trans (congrArg (fun d : G.Dart => d.fst) mate).symm

/-- With one extra pair, all five other candidates saturate the cut. -/
theorem remaining_exposed (lower : 5 ≤ Fintype.card
      (GoertzelV24CubicSmallBoundaryCycle.CrossingSideDart G (F data root cubic closing).imageSide))
    (p q : Fin 7) (ne : p ≠ q) (mate : (port data root p).symm = port data root q)
    (r : Fin 7) (rp : r ≠ p) (rq : r ≠ q) :
    ¬ (F data root cubic closing).imageSide (port data root r).snd := by
  classical
  let index := fun d : GoertzelV24CubicSmallBoundaryCycle.CrossingSideDart G
      (F data root cubic closing).imageSide =>
    portCoordinate.symm ((F data root cubic closing).crossingIndex d)
  have reading (d) : port data root (index d) = d.val := by
    have eq := congrArg Subtype.val
      (portCoordinate.apply_symm_apply ((F data root cubic closing).crossingIndex d))
    exact (congrArg (dart data root) eq).trans
      ((F data root cubic closing).crossingIndex_dart d)
  have pin := inside_of_mate data root cubic closing p q mate
  have qin := inside_of_mate data root cubic closing q p
    ((congrArg SimpleGraph.Dart.symm mate).symm.trans (by simp))
  let embed : GoertzelV24CubicSmallBoundaryCycle.CrossingSideDart G
      (F data root cubic closing).imageSide → {r : Fin 7 // r ≠ p ∧ r ≠ q} := fun d =>
    ⟨index d,by
      constructor
      · intro eq
        have read := reading d
        rw [eq] at read
        exact d.property.2 (read ▸ pin)
      · intro eq
        have read := reading d
        rw [eq] at read
        exact d.property.2 (read ▸ qin)⟩
  have embedInj : Function.Injective embed := by
    intro a b eq
    apply Subtype.ext
    have h := congrArg (fun x => port data root x.val) eq
    simpa only [embed,reading] using h
  have size : Fintype.card {r : Fin 7 // r ≠ p ∧ r ≠ q} = 5 := by
    exact five_others p q ne
  have onto : Function.Surjective embed := by
    by_contra hn
    have h := Fintype.card_lt_of_injective_not_surjective embed embedInj hn
    omega
  obtain ⟨d,hd⟩ := onto ⟨r,rp,rq⟩
  have eq : index d = r := congrArg Subtype.val hd
  have read := reading d
  rw [eq] at read
  exact read.symm ▸ d.property.2

include cubic closing in
theorem inside_connected : (G.induce {v | keep data root v}).Connected := by
  have finite : ∀ v : Vertex, ∃ n : Fin 5, diagram.pathCheck n.val 0 v = true := by
    decide +kernel
  have conn := (F data root cubic closing).image_connected 0 (fun v => by
    obtain ⟨n,hn⟩ := finite v
    exact ⟨n.val,diagram.pathCheck_sound hn⟩)
  have eq : (F data root cubic closing).imageSide = keep data root := by
    funext v
    exact propext (keep_iff data root cubic closing v).symm
  rwa [eq] at conn

include cubic closing injective in
theorem alpha_with_chord
    (lower : 5 ≤ Fintype.card
      (GoertzelV24CubicSmallBoundaryCycle.CrossingSideDart G (F data root cubic closing).imageSide))
    (p q : Fin 7) (ne : p ≠ q) (mate : (port data root p).symm = port data root q)
    (d : D) :
    retainedCappedAlpha data.toRotationSystem (keep data root)
        (darts data root cubic closing injective d) =
      darts data root cubic closing injective
        ((Equiv.sumCongr edgeFlip (Equiv.refl (Fin 7)) * swap (Sum.inr p : D) (Sum.inr q)) d) := by
  apply Subtype.ext
  cases d with
  | inl i =>
    have rev := dart_flip data root cubic closing _ _ (internal_flip i)
    simp only [Perm.mul_apply,show swap (Sum.inr p : D) (Sum.inr q) (Sum.inl i) = Sum.inl i
      from swap_apply_of_ne_of_ne (by intro h;cases h) (by intro h;cases h),
      Equiv.sumCongr_apply]
    rw [retainedCappedAlpha_apply_internal]
    · exact rev
    · apply (keep_iff data root cubic closing _).mpr
      change (F data root cubic closing).imageSide (rawDart data root (.inl i)).snd
      exact ⟨(coordinates (.inl (edgeFlip i))).1,
        (dart_fst data root _).symm.trans (congrArg (fun d : G.Dart => d.fst) rev).symm⟩
  | inr r =>
    by_cases rp : r = p
    · subst r
      simp only [Perm.mul_apply,swap_apply_left,Equiv.sumCongr_apply]
      rw [retainedCappedAlpha_apply_internal]
      · exact mate
      · exact (keep_iff data root cubic closing _).mpr
          (inside_of_mate data root cubic closing p q mate)
    · by_cases rq : r = q
      · subst r
        simp only [Perm.mul_apply,swap_apply_right,Equiv.sumCongr_apply]
        rw [retainedCappedAlpha_apply_internal]
        · change (port data root q).symm = port data root p
          simpa only [SimpleGraph.Dart.symm_symm] using (congrArg SimpleGraph.Dart.symm mate).symm
        · exact (keep_iff data root cubic closing _).mpr
            (inside_of_mate data root cubic closing q p
              ((congrArg SimpleGraph.Dart.symm mate).symm.trans (by simp)))
      · have leaves := remaining_exposed data root cubic closing lower p q ne mate r rp rq
        have outside : ¬ keep data root (port data root r).snd :=
          fun h => leaves ((keep_iff data root cubic closing _).mp h)
        simp only [Perm.mul_apply,show swap (Sum.inr p : D) (Sum.inr q) (Sum.inr r) = Sum.inr r
          from swap_apply_of_ne_of_ne (by simpa using rp) (by simpa using rq),
          Equiv.sumCongr_apply]
        exact congrArg Subtype.val (retainedCappedAlpha_apply_boundary data.toRotationSystem
          (keep data root) (darts data root cubic closing injective (.inr r)) outside)

include cubic closing injective in
theorem phi_with_chord
    (lower : 5 ≤ Fintype.card
      (GoertzelV24CubicSmallBoundaryCycle.CrossingSideDart G (F data root cubic closing).imageSide))
    (p q : Fin 7) (ne : p ≠ q) (mate : (port data root p).symm = port data root q)
    (d : D) :
    retainedCappedFacePerm data.toRotationSystem (keep data root)
        (darts data root cubic closing injective d) =
      darts data root cubic closing injective (L0WiredCapChordSplit.chordPhi p q d) := by
  have rotates (x : D) :
      retainedRho data.toRotationSystem (keep data root)
          (darts data root cubic closing injective x) =
        darts data root cubic closing injective (piece.rho x) := by
    apply Subtype.ext
    change data.vertexRotation (dart data root (coordinates x)) =
      dart data root (coordinates (piece.rho x))
    rw [piece_rotate]
    exact (dart_rotate data root cubic _).symm
  change retainedRho data.toRotationSystem (keep data root)
      (retainedCappedAlpha data.toRotationSystem (keep data root)
        (darts data root cubic closing injective d)) = _
  rw [alpha_with_chord data root cubic closing injective lower p q ne mate,rotates]
  rfl

include cubic closing injective in
theorem boundary_lower (regular : G.IsRegularOfDegree 3)
    (cyclic : CyclicallyFiveEdgeConnected G) (space : 17 ≤ Fintype.card V) :
    5 ≤ Fintype.card
      (GoertzelV24CubicSmallBoundaryCycle.CrossingSideDart G (F data root cubic closing).imageSide) := by
  have card := (F data root cubic closing).card_imageSide injective
  have bound := (F data root cubic closing).crossing_card_le
  have ports : Fintype.card (Realization.Unpaired (P := diagram)) = 7 := by
    rw [Fintype.card_subtype]
    decide +kernel
  rw [ports] at bound
  simp only [Fintype.card_fin] at card
  have cycle := CyclicFiveBoundary.hasCycle_of_boundary_card_lt_card_add_two regular
    (F data root cubic closing).imageSide (Fintype.card_pos_iff.mp (by omega)) (by omega)
  have partition := Fintype.card_subtype_compl (F data root cubic closing).imageSide
  exact CyclicFiveBoundary.five_le_crossing_card regular cyclic _ cycle (by omega)

include cubic closing injective in
/-- The actual source geometry supplies all seven ports. An exact
five-cut is excluded here by the concrete boundary rotation, rather than
by strengthening cyclic connectivity to internal-six connectivity. -/
theorem seven_ports_leave
    (triangles : Realization.TriangleFree (G := G))
    (squares : Realization.FourCycleFree (G := G))
    (regular : G.IsRegularOfDegree 3) (cyclic : CyclicallyFiveEdgeConnected G)
    (space : 17 ≤ Fintype.card V)
    (sphere : OrbitSphericalCubicMapData data.toRotationSystem)
    (two : OrbitFacesTwoSided data.toRotationSystem) (connected : G.Connected)
    (rotation : VertexRotationCyclic data.toRotationSystem)
    (raw : Realization.Unpaired (P := diagram)) :
    ¬ (F data root cubic closing).imageSide ((F data root cubic closing).dart raw.val).snd := by
  classical
  intro returns
  let p := portCoordinate.symm raw
  have pcoord : portCoordinate p = raw := portCoordinate.apply_symm_apply raw
  have pin : (F data root cubic closing).imageSide (port data root p).snd := by
    change (F data root cubic closing).imageSide
      ((F data root cubic closing).dart (portCoordinate p).val).snd
    rwa [pcoord]
  obtain ⟨rawq,ne,mate⟩ := (F data root cubic closing).unpaired_mate injective
    (portCoordinate p) pin
  let q := portCoordinate.symm rawq
  have qcoord : portCoordinate q = rawq := portCoordinate.apply_symm_apply rawq
  have pq : p ≠ q := by
    intro eq
    apply ne
    rw [← qcoord,eq]
  have pair : (port data root p).symm = port data root q := by
    change ((F data root cubic closing).dart (portCoordinate p).val).symm =
      (F data root cubic closing).dart (portCoordinate q).val
    rwa [qcoord]
  have short : L0WiredCapChordSplit.ShortFree p q := by
    exact (F data root cubic closing).unpaired_no_short_path injective triangles squares
      (portCoordinate p) (portCoordinate q) pair
  obtain ⟨a,b,ap,aq,bp,bq,apart⟩ := L0WiredCapChordSplit.different_orbits p q pq short
  have lower := boundary_lower data root cubic closing injective regular cyclic space
  have aout := remaining_exposed data root cubic closing lower p q pq pair a ap aq
  have bout := remaining_exposed data root cubic closing lower p q pq pair b bp bq
  let first : BoundaryDart data.toRotationSystem (keep data root) :=
    ⟨darts data root cubic closing injective (.inr a),fun h =>
      aout ((keep_iff data root cubic closing _).mp h)⟩
  let second : BoundaryDart data.toRotationSystem (keep data root) :=
    ⟨darts data root cubic closing injective (.inr b),fun h =>
      bout ((keep_iff data root cubic closing _).mp h)⟩
  have ab : a ≠ b := by
    intro eq
    apply apart
    rw [eq]
  have distinct : first ≠ second := by
    intro eq
    have dartsEq := congrArg (fun x => x.val) eq
    exact ab (Sum.inr_injective ((darts data root cubic closing injective).injective dartsEq))
  let other : Finset V := Finset.univ.filter (fun v => ¬ keep data root v)
  have keepEq : deletedRegionKeep other = keep data root := by
    funext v
    apply propext
    simp [deletedRegionKeep,other,keep,deletedSideKeep]
  have insideConn := inside_connected data root cubic closing
  have outsideConn : (G.induce {v | ¬ keep data root v}).Connected := by
    have sides : {v | ¬ keep data root v} = {v | L0WiredCapBoundary.outsideKeep data root v} := by
      ext v
      change (¬¬ deletedRegionKeep (deleted data root) v) ↔ deletedRegionKeep (deleted data root) v
      exact not_not
    rw [sides]
    exact L0WiredCapBoundary.outside_connected data root cubic closing injective regular cyclic space
  have cyclicHub := canonicalHubRotation_isCycle_of_planarBond data other
    (keepEq.symm ▸ first.val) sphere two connected rotation
    (keepEq.symm ▸ insideConn) (keepEq.symm ▸ outsideConn)
    (keepEq.symm ▸ first) (keepEq.symm ▸ second) (by simpa using distinct)
  have cycle : (retainedRegionBoundarySuccessor data.toRotationSystem (keep data root)).IsCycle := by
    have h := cyclicHub.inv
    change (retainedRegionBoundarySuccessor data.toRotationSystem (deletedRegionKeep other)).IsCycle at h
    rw [keepEq] at h
    exact h
  have same := (nextHitPerm_sameCycle_iff
      (retainedCappedFacePerm data.toRotationSystem (keep data root))
      (fun d => ¬ keep data root (data.toRotationSystem.vertOf (data.toRotationSystem.alpha d.val)))
      first second).mp
    (cycle.sameCycle
      (StructuralCutRLink.retainedSuccessor_ne_self _ _ two first)
      (StructuralCutRLink.retainedSuccessor_ne_self _ _ two second))
  have conjugacy : (darts data root cubic closing injective).permCongr
      (L0WiredCapChordSplit.chordPhi p q) =
        retainedCappedFacePerm data.toRotationSystem (keep data root) := by
    apply Equiv.ext
    intro x
    obtain ⟨d,rfl⟩ := (darts data root cubic closing injective).surjective x
    simpa only [Equiv.permCongr_apply,Equiv.symm_apply_apply] using
      (phi_with_chord data root cubic closing injective lower p q pq pair d).symm
  change (retainedCappedFacePerm data.toRotationSystem (keep data root)).SameCycle
    (darts data root cubic closing injective (.inr a))
    (darts data root cubic closing injective (.inr b)) at same
  rw [← conjugacy] at same
  exact apart ((permCongr_sameCycle_iff (darts data root cubic closing injective)
    (L0WiredCapChordSplit.chordPhi p q) (.inr a) (.inr b)).mp same)

omit closing injective in
/-- Actual facial input supplies the entire open occurrence on the
spherical cyclic-five domain. Extra internal edges are not a premise or
an unresolved alternative for this particular trace. -/
theorem face_geometry (C : data.toRotationSystem.EdgeColoring Color)
    (tait : data.toRotationSystem.IsTaitEdgeColoring C) (readings : FaceReadings data root C)
    (regular : G.IsRegularOfDegree 3) (cyclic : CyclicallyFiveEdgeConnected G)
    (space : 17 ≤ Fintype.card V)
    (sphere : OrbitSphericalCubicMapData data.toRotationSystem)
    (two : OrbitFacesTwoSided data.toRotationSystem) (connected : G.Connected)
    (rotation : VertexRotationCyclic data.toRotationSystem) :
    ∃ closing : Closings data root, Function.Injective (vertex data root) ∧
      ∀ p : Realization.Unpaired (P := diagram),
        ¬ (realization data root cubic closing).imageSide
          ((realization data root cubic closing).dart p.val).snd := by
  obtain ⟨triangles,squares⟩ := Realization.girth_of_cyclicallyFive data regular cyclic (by omega)
  obtain ⟨closing,injective⟩ := face_readings_supply_injective_trace data root cubic C tait
    readings.first readings.second readings.small readings.capRed readings.capBlue
    readings.pathBlue readings.pathRed readings.outerRed triangles squares
  exact ⟨closing,injective,seven_ports_leave data root cubic closing injective triangles squares
    regular cyclic space sphere two connected rotation⟩

end
end Mettapedia.GraphTheory.FourColor.L0WiredCapCyclicFiveExposure
