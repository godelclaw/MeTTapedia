import Mettapedia.GraphTheory.FourColor.L0BlueSourceChord
import Mettapedia.GraphTheory.FourColor.Compositional.ConnectedShoreLeafDeletion
import Mettapedia.GraphTheory.FourColor.StructuralCutPlanarBondPatch

/-! # Returning source contacts and connected complementary shores

Colour compatibility and the exposed twelve-vertex core restrict every
additional internal edge to one old-tip attachment. Under that attachment
the tip is a leaf of the original connected complementary shore. Its
deletion preserves connectedness, contradicting the two facial boundary
orbits of the attachment. No future colouring is supplied.
-/
namespace Mettapedia.GraphTheory.FourColor.L0BlueSourceExposure

open Equiv Equiv.Perm _root_.SimpleGraph SimpleGraphDartRotation
open PartialCubicDartSeparation L0RedClosingTrace L0BlueSourcePatch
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
set_option maxRecDepth 8192

def portCoordinate : Fin 9 ≃ Realization.Unpaired (P := diagram) :=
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

def oldPort : Fin 9 → Fin 8 := ![0,1,2,3,4,5,6,6,7]
private theorem oldPort_slot : ∀ p : Fin 9, p ≠ 6 → p ≠ 7 →
    L0BlueClosingCore.coreSlot (L0BlueClosingCore.port (oldPort p)) = port p := by decide +kernel

private theorem same_colour_cases : ∀ p q : Fin 9, p ≠ q →
    L0BlueClosingGeometry.colours (port p) = L0BlueClosingGeometry.colours (port q) →
    (p.val < 4 ∧ q=6) ∨ (q.val < 4 ∧ p=6) ∨
      (p≠6 ∧ p≠7 ∧ q≠6 ∧ q≠7) := by
  intro p q
  fin_cases p <;> fin_cases q <;> decide +kernel

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  (data : Data G) (root : G.Dart)
  (cubic : PhysicalForkCodeFaces.Cubic3 data.toRotationSystem)
  (closing : Closings data root)
  (injective : Function.Injective (vertex data root))
local instance sourceExposureEdgeDecidableEq : DecidableEq G.edgeSet := Subtype.instDecidableEq

abbrev coreSide := (L0BlueClosingCore.coreRealization (F data root cubic closing)).imageSide
abbrev tip := vertex data root 10
abbrev portDart (p : Fin 9) := rawDart data root cubic closing (.inr p)

theorem image_core_or_tip (v : V) :
    (F data root cubic closing).imageSide v ↔ coreSide data root cubic closing v ∨ v=tip data root := by
  constructor
  · rintro ⟨i,same⟩
    have finite : ∀ i : Vertex, i=10 ∨ ∃ j, L0BlueClosingCore.coreVertex j=i := by decide +kernel
    rcases finite i with h | ⟨j,h⟩
    · exact Or.inr (same.symm.trans (congrArg (vertex data root) h))
    · exact Or.inl ⟨j,(congrArg (vertex data root) h).trans same⟩
  · rintro (⟨i,same⟩ | same)
    · exact ⟨L0BlueClosingCore.coreVertex i,same⟩
    · exact ⟨10,same.symm⟩

theorem oldPort_dart (p : Fin 9) (a : p≠6) (b : p≠7) :
    (L0BlueClosingCore.coreRealization (F data root cubic closing)).dart
      (L0BlueClosingCore.port (oldPort p)) = portDart data root cubic closing p := by
  exact congrArg (F data root cubic closing).dart (oldPort_slot p a b)

theorem oldPort_inside (p : Fin 9) (a : p≠6) (b : p≠7) :
    coreSide data root cubic closing (portDart data root cubic closing p).fst := by
  refine ⟨(L0BlueClosingCore.port (oldPort p)).1,?_⟩
  exact ((L0BlueClosingCore.coreRealization (F data root cubic closing)).fst _).symm.trans
    (congrArg (fun d : G.Dart => d.fst) (oldPort_dart data root cubic closing p a b))

include injective in
theorem portDart_injective : Function.Injective (portDart data root cubic closing) := by
  intro p q same
  exact Sum.inr_injective (coordinates.injective
    ((F data root cubic closing).dart_injective injective same))

variable (paint : G.Dart → Color)
  (symmetric : ∀ d, paint d.symm = paint d)
  (read : ∀ d, paint ((F data root cubic closing).dart d) = L0BlueClosingGeometry.colours d)
  (exposed : ∀ p : Realization.Unpaired (P := L0BlueClosingCore.core),
    ¬ coreSide data root cubic closing
      ((L0BlueClosingCore.coreRealization (F data root cubic closing)).dart p.val).snd)

include symmetric read exposed in
theorem return_pair (p q : Fin 9) (ne : p≠q)
    (mate : (portDart data root cubic closing p).symm = portDart data root cubic closing q) :
    (p.val < 4 ∧ q=6) ∨ (q.val < 4 ∧ p=6) := by
  have colours : L0BlueClosingGeometry.colours (port p) = L0BlueClosingGeometry.colours (port q) :=
    (read (port p)).symm.trans ((symmetric (portDart data root cubic closing p)).symm.trans
      ((congrArg paint mate).trans (read (port q))))
  rcases same_colour_cases p q ne colours with h | h | ⟨p6,p7,q6,q7⟩
  · exact Or.inl h
  · exact Or.inr h
  · exfalso
    have openPort := (L0BlueClosingCore.portCoordinate (oldPort p)).property
    have no := exposed ⟨L0BlueClosingCore.port (oldPort p),openPort⟩
    rw [oldPort_dart data root cubic closing p p6 p7] at no
    apply no
    have inside : coreSide data root cubic closing (portDart data root cubic closing q).fst :=
      oldPort_inside data root cubic closing q q6 q7
    have endpoints : (portDart data root cubic closing p).snd =
        (portDart data root cubic closing q).fst := congrArg (fun d : G.Dart => d.fst) mate
    rw [endpoints]
    exact inside

include injective symmetric read exposed in
theorem seven_leaves : ¬ (F data root cubic closing).imageSide
    (portDart data root cubic closing 7).snd := by
  intro inside
  obtain ⟨q,ne,mate⟩ := (F data root cubic closing).unpaired_mate injective (portCoordinate 7) inside
  let j := portCoordinate.symm q
  have jq : portCoordinate j = q := portCoordinate.apply_symm_apply q
  have nj : (7 : Fin 9) ≠ j := by intro h;apply ne;rw [← jq,← h]
  have paired : (portDart data root cubic closing 7).symm = portDart data root cubic closing j := by
    change (portDart data root cubic closing 7).symm = (F data root cubic closing).dart (portCoordinate j).val
    rw [jq];exact mate
  rcases return_pair data root cubic closing paint symmetric read exposed 7 j nj paired with h | h
  · omega
  · exact (by decide : (7 : Fin 9)≠6) h.2

include injective symmetric read exposed in
theorem remaining_leaves (r : Fin 4)
    (mate : (portDart data root cubic closing (r.castLE (by decide))).symm =
      portDart data root cubic closing 6)
    (p : Fin 9) (pr : p ≠ r.castLE (by decide)) (p6 : p≠6) :
    ¬ (F data root cubic closing).imageSide (portDart data root cubic closing p).snd := by
  intro inside
  obtain ⟨q,ne,pair⟩ := (F data root cubic closing).unpaired_mate injective (portCoordinate p) inside
  let j := portCoordinate.symm q
  have jq : portCoordinate j = q := portCoordinate.apply_symm_apply q
  have nj : p ≠ j := by intro h;apply ne;rw [← jq,← h]
  have paired : (portDart data root cubic closing p).symm = portDart data root cubic closing j := by
    change (portDart data root cubic closing p).symm = (F data root cubic closing).dart (portCoordinate j).val
    rw [jq];exact pair
  have j6 : j=6 := by
    rcases return_pair data root cubic closing paint symmetric read exposed p j nj paired with h | h
    · exact h.2
    · exact (p6 h.2).elim
  rw [j6,← mate] at paired
  apply pr
  apply portDart_injective data root cubic closing injective
  simpa only [SimpleGraph.Dart.symm_symm] using congrArg SimpleGraph.Dart.symm paired

include symmetric read exposed in
theorem tip_leaf (r : Fin 4)
    (mate : (portDart data root cubic closing (r.castLE (by decide))).symm =
      portDart data root cubic closing 6) :
    ∀ a b, ¬ coreSide data root cubic closing a → ¬ coreSide data root cubic closing b →
      G.Adj (tip data root) a → G.Adj (tip data root) b → a=b := by
  have unique (a : V) (outside : ¬ coreSide data root cubic closing a) (adj : G.Adj (tip data root) a) :
      a = (portDart data root cubic closing 7).snd := by
    let d : G.Dart := ⟨(tip data root,a),adj⟩
    obtain ⟨s,hs⟩ := (F data root cubic closing).slots_surjective 10 d rfl
    fin_cases s
    · have reached : a = vertex data root 9 :=
        (congrArg (fun d : G.Dart => d.snd) hs).symm.trans
          ((F data root cubic closing).snd_of_flip (by decide : diagram.flip (10,0)=some (9,2)))
      exact (outside ⟨9,reached.symm⟩).elim
    · have reversed : (portDart data root cubic closing 6).symm =
          portDart data root cubic closing (r.castLE (by decide)) := by
        simpa only [SimpleGraph.Dart.symm_symm] using (congrArg SimpleGraph.Dart.symm mate).symm
      have reached : a = (portDart data root cubic closing (r.castLE (by decide))).fst :=
        (congrArg (fun d : G.Dart => d.snd) hs).symm.trans (congrArg (fun d : G.Dart => d.fst) reversed)
      apply (outside ?_).elim
      rw [reached]
      exact oldPort_inside data root cubic closing _ (by intro h;have := congrArg Fin.val h; simp at this;omega)
        (by intro h;have := congrArg Fin.val h;simp at this;omega)
    · exact (congrArg (fun d : G.Dart => d.snd) hs).symm
  intro a b ha hb aa ab
  exact (unique a ha aa).trans (unique b hb ab).symm

include injective symmetric read exposed in
theorem outside_connected_under_return
    (conn : (G.induce {v | ¬ coreSide data root cubic closing v}).Connected)
    (r : Fin 4)
    (mate : (portDart data root cubic closing (r.castLE (by decide))).symm =
      portDart data root cubic closing 6) :
    (G.induce {v | ¬ keep data root v}).Connected := by
  have surviving := seven_leaves data root cubic closing injective paint symmetric read exposed
  have beyond : ∃ v, ¬ coreSide data root cubic closing v ∧ v≠tip data root := by
    refine ⟨(portDart data root cubic closing 7).snd,?_,?_⟩
    · intro inside
      exact surviving ((image_core_or_tip data root cubic closing _).mpr (Or.inl inside))
    · intro same
      exact surviving ⟨10,same.symm⟩
  have reduced := Compositional.ConnectedShoreLeafDeletion.connected
    (fun v => ¬ coreSide data root cubic closing v) (tip data root) conn
    (tip_leaf data root cubic closing paint symmetric read exposed r mate) beyond
  have same : {v | ¬ keep data root v} =
      {v | ¬ coreSide data root cubic closing v ∧ v≠tip data root} := by
    ext v
    change (¬ keep data root v) ↔ _
    rw [keep_iff,image_core_or_tip]
    exact not_or
  rwa [← same] at reduced


include injective symmetric read exposed in
theorem alpha_with_return (r : Fin 4)
    (mate : (portDart data root cubic closing (r.castLE (by decide))).symm =
      portDart data root cubic closing 6) (d : D) :
    retainedCappedAlpha data.toRotationSystem (keep data root)
        (darts data root cubic closing injective d) =
      darts data root cubic closing injective
        ((Equiv.sumCongr edgeFlip (Equiv.refl (Fin 9)) *
          swap (Sum.inr (r.castLE (by decide)) : D) (Sum.inr 6)) d) := by
  apply Subtype.ext
  cases d with
  | inl i =>
    have rev := (F data root cubic closing).flip_eq _ _ (internal_flip i)
    simp only [Perm.mul_apply,show swap (Sum.inr (r.castLE (by decide)) : D) (Sum.inr 6) (Sum.inl i) = Sum.inl i
      from swap_apply_of_ne_of_ne (by intro h;cases h) (by intro h;cases h),Equiv.sumCongr_apply]
    rw [retainedCappedAlpha_apply_internal]
    · exact rev
    · apply (keep_iff data root cubic closing _).mpr
      exact ⟨(coordinates (.inl (edgeFlip i))).1,
        ((F data root cubic closing).fst _).symm.trans (congrArg (fun d : G.Dart => d.fst) rev).symm⟩
  | inr p =>
    by_cases pr : p = r.castLE (by decide)
    · subst p
      simp only [Perm.mul_apply,swap_apply_left,Equiv.sumCongr_apply]
      rw [retainedCappedAlpha_apply_internal]
      · exact mate
      · apply (keep_iff data root cubic closing _).mpr
        exact ⟨10,((F data root cubic closing).fst (10,1)).symm.trans
          (congrArg (fun d : G.Dart => d.fst) mate).symm⟩
    · by_cases p6 : p=6
      · subst p
        simp only [Perm.mul_apply,swap_apply_right,Equiv.sumCongr_apply]
        rw [retainedCappedAlpha_apply_internal]
        · change (portDart data root cubic closing 6).symm =
            portDart data root cubic closing (r.castLE (by decide))
          simpa only [SimpleGraph.Dart.symm_symm] using (congrArg SimpleGraph.Dart.symm mate).symm
        · apply (keep_iff data root cubic closing _).mpr
          refine ⟨(coordinates (.inr (r.castLE (by decide)))).1,?_⟩
          exact ((F data root cubic closing).fst _).symm.trans
            (congrArg (fun d : G.Dart => d.snd) mate)
      · have leaves := remaining_leaves data root cubic closing injective paint symmetric read exposed r mate p pr p6
        have outside : ¬ keep data root (portDart data root cubic closing p).snd :=
          fun h => leaves ((keep_iff data root cubic closing _).mp h)
        simp only [Perm.mul_apply,show swap (Sum.inr (r.castLE (by decide)) : D) (Sum.inr 6) (Sum.inr p) = Sum.inr p
          from swap_apply_of_ne_of_ne (by simpa using pr) (by simpa using p6),Equiv.sumCongr_apply]
        exact congrArg Subtype.val (retainedCappedAlpha_apply_boundary data.toRotationSystem
          (keep data root) (darts data root cubic closing injective (.inr p)) outside)

include injective symmetric read exposed in
theorem phi_with_return (r : Fin 4)
    (mate : (portDart data root cubic closing (r.castLE (by decide))).symm =
      portDart data root cubic closing 6) (d : D) :
    retainedCappedFacePerm data.toRotationSystem (keep data root)
        (darts data root cubic closing injective d) =
      darts data root cubic closing injective (L0BlueSourceChord.chordPhi r d) := by
  have rotates (x : D) :
      retainedRho data.toRotationSystem (keep data root)
          (darts data root cubic closing injective x) =
        darts data root cubic closing injective (piece.rho x) := by
    apply Subtype.ext
    change data.vertexRotation ((F data root cubic closing).dart (coordinates x)) =
      (F data root cubic closing).dart (coordinates (piece.rho x))
    rw [piece_rotate]
    exact ((F data root cubic closing).rotate_eq _).symm
  change retainedRho data.toRotationSystem (keep data root)
      (retainedCappedAlpha data.toRotationSystem (keep data root)
        (darts data root cubic closing injective d)) = _
  rw [alpha_with_return data root cubic closing injective paint symmetric read exposed r mate,rotates]
  rfl

include injective symmetric read exposed in
/-- A return would leave a connected complement but two distinct facial
boundary orbits. Spherical bond geometry rules out that combination. -/
theorem return_impossible
    (conn : (G.induce {v | ¬ coreSide data root cubic closing v}).Connected)
    (sphere : OrbitSphericalCubicMapData data.toRotationSystem)
    (two : OrbitFacesTwoSided data.toRotationSystem) (connected : G.Connected)
    (rotation : VertexRotationCyclic data.toRotationSystem)
    (r : Fin 4)
    (mate : (portDart data root cubic closing (r.castLE (by decide))).symm =
      portDart data root cubic closing 6) : False := by
  classical
  have aout := remaining_leaves data root cubic closing injective paint symmetric read exposed r mate 7
    (by intro h;have := congrArg Fin.val h;simp at this;omega) (by decide)
  have bout := remaining_leaves data root cubic closing injective paint symmetric read exposed r mate
    (L0BlueSourceChord.other r) (by intro h;have := congrArg Fin.val h;simp [L0BlueSourceChord.other] at this)
    (by intro h;have := congrArg Fin.val h;simp [L0BlueSourceChord.other] at this;omega)
  let first : BoundaryDart data.toRotationSystem (keep data root) :=
    ⟨darts data root cubic closing injective (.inr 7),fun h =>
      aout ((keep_iff data root cubic closing _).mp h)⟩
  let second : BoundaryDart data.toRotationSystem (keep data root) :=
    ⟨darts data root cubic closing injective (.inr (L0BlueSourceChord.other r)),fun h =>
      bout ((keep_iff data root cubic closing _).mp h)⟩
  have distinct : first≠second := by
    intro eq
    have same := Sum.inr_injective ((darts data root cubic closing injective).injective
      (congrArg (fun x => x.val) eq))
    have values := congrArg Fin.val same
    simp [L0BlueSourceChord.other] at values
    omega
  let other : Finset V := Finset.univ.filter (fun v => ¬ keep data root v)
  have keepEq : deletedRegionKeep other = keep data root := by
    funext v
    apply propext
    simp [deletedRegionKeep,other,keep,deletedSideKeep]
  have insideConn := actual_connected data root cubic closing
  have outsideConn := outside_connected_under_return data root cubic closing injective paint symmetric read exposed conn r mate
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
  have conjugacy : (darts data root cubic closing injective).permCongr (L0BlueSourceChord.chordPhi r) =
      retainedCappedFacePerm data.toRotationSystem (keep data root) := by
    apply Equiv.ext
    intro x
    obtain ⟨d,rfl⟩ := (darts data root cubic closing injective).surjective x
    simpa only [Equiv.permCongr_apply,Equiv.symm_apply_apply] using
      (phi_with_return data root cubic closing injective paint symmetric read exposed r mate d).symm
  change (retainedCappedFacePerm data.toRotationSystem (keep data root)).SameCycle
    (darts data root cubic closing injective (.inr 7))
    (darts data root cubic closing injective (.inr (L0BlueSourceChord.other r))) at same
  rw [← conjugacy] at same
  exact L0BlueSourceChord.different_orbits r
    ((permCongr_sameCycle_iff (darts data root cubic closing injective)
      (L0BlueSourceChord.chordPhi r) _ _).mp same)

include injective symmetric read exposed in
/-- Native connected-shore geometry exposes all nine source contacts.
No extra no-return hypothesis is imposed on the source. -/
theorem nine_ports_leave
    (conn : (G.induce {v | ¬ coreSide data root cubic closing v}).Connected)
    (sphere : OrbitSphericalCubicMapData data.toRotationSystem)
    (two : OrbitFacesTwoSided data.toRotationSystem) (connected : G.Connected)
    (rotation : VertexRotationCyclic data.toRotationSystem)
    (p : Realization.Unpaired (P := diagram)) :
    ¬ (F data root cubic closing).imageSide ((F data root cubic closing).dart p.val).snd := by
  intro inside
  obtain ⟨q,ne,mate⟩ := (F data root cubic closing).unpaired_mate injective p inside
  let a := portCoordinate.symm p
  let b := portCoordinate.symm q
  have ap : portCoordinate a = p := portCoordinate.apply_symm_apply p
  have bq : portCoordinate b = q := portCoordinate.apply_symm_apply q
  have different : a≠b := by intro eq;apply ne;rw [← bq,← ap,eq]
  have paired : (portDart data root cubic closing a).symm = portDart data root cubic closing b := by
    change ((F data root cubic closing).dart (portCoordinate a).val).symm =
      (F data root cubic closing).dart (portCoordinate b).val
    rwa [ap,bq]
  rcases return_pair data root cubic closing paint symmetric read exposed a b different paired with h | h
  · rw [h.2] at paired
    exact return_impossible data root cubic closing injective paint symmetric read exposed conn sphere two connected rotation
      ⟨a.val,h.1⟩ paired
  · rw [h.2] at paired
    have reversed := (congrArg SimpleGraph.Dart.symm paired).symm
    simp only [SimpleGraph.Dart.symm_symm] at reversed
    exact return_impossible data root cubic closing injective paint symmetric read exposed conn sphere two connected rotation
      ⟨b.val,h.1⟩ reversed

end
end Mettapedia.GraphTheory.FourColor.L0BlueSourceExposure
