import Mettapedia.GraphTheory.FourColor.L0BlueSourceNative
import Mettapedia.GraphTheory.FourColor.L0RedClosingExchange
import Mettapedia.GraphTheory.FourColor.PortTangleKempeIsomorphism

/-! # The nine-vertex sewn window is the literal native exterior

Local source stars and the actual complementary shore partition every
retained vertex and dart. Seam incidences retain their original edge
reversal. The resulting isomorphism carries complete colouring witnesses
and Kempe histories, including all six original ordered ports.
-/
namespace Mettapedia.GraphTheory.FourColor.L0BlueWindowNativeIso

open _root_.SimpleGraph SimpleGraphDartRotation PartialCubicDartSeparation
open GoertzelV24RotationCutDartDecomposition GoertzelV24VertexSidePrimalKempeTrail
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24DeletedRegionRotationSplice
open PortTangleKempeHistory PortTangleKempeRestriction VertexShoreKempeTransport
open L0RedClosingTrace
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384

def localVertex : Fin 9 → Vertex := ![0,2,3,4,5,6,7,11,12]
def localSlot : L0BlueWindow.LocalDart → Slot
  | .inl (i,false) => ![(0,0),(0,1),(2,1),(3,1),(4,2),(5,1),(6,1),(2,2),(11,2)] i
  | .inl (i,true) => ![(7,1),(4,1),(3,0),(4,0),(5,0),(6,0),(7,0),(11,0),(12,1)] i
  | .inr (.inl p) => ![(2,0),(12,0),(0,2)] p
  | .inr (.inr q) => L0BlueSourcePatch.port (q.castLE (by decide))

theorem local_vertex_injective : Function.Injective localVertex := by decide +kernel
theorem local_slot_injective : Function.Injective localSlot := by decide +kernel
theorem local_slot_vertex : ∀ d, (localSlot d).1 = localVertex (L0BlueWindow.patch.vert d) := by decide +kernel
theorem local_kept : ∀ v, L0RedClosingExchange.slotKeep (localVertex v) := by decide +kernel
theorem local_vertex_covers : ∀ v, L0RedClosingExchange.slotKeep v → ∃ w, localVertex w=v := by decide +kernel
theorem local_slot_covers : ∀ v s, L0RedClosingExchange.slotKeep v → ∃ d, localSlot d=(v,s) := by decide +kernel
theorem local_flip : ∀ i, diagram.flip (localSlot (.inl i)) =
    some (localSlot (.inl (L0BlueWindow.patch.alpha i))) := by decide +kernel

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  (data : Data G) (root : G.Dart)
  (cubic : PhysicalForkCodeFaces.Cubic3 data.toRotationSystem)
  (closing : Closings data root) (injective : Function.Injective (vertex data root))
  (exposed : ∀ p : Realization.Unpaired (P := diagram),
    ¬ (L0BlueSourcePatch.F data root cubic closing).imageSide
      ((L0BlueSourcePatch.F data root cubic closing).dart p.val).snd)
local instance windowIsoEdgeDecidableEq : DecidableEq G.edgeSet := Subtype.instDecidableEq

abbrev sourceKeep := L0BlueSourcePatch.keep data root
abbrev nativeKeep := L0RedClosingPath.keep data root
abbrev R := L0BlueSourceNative.outside data root cubic closing injective exposed
abbrev OutsideVertex := {v // ¬sourceKeep data root v}
abbrev OutsideInterior := InternalDart data.toRotationSystem (fun v => ¬sourceKeep data root v)
abbrev Model := series L0BlueWindow.patch (R data root cubic closing injective exposed)
abbrev ModelInterior := (L0BlueWindow.Interior ⊕ OutsideInterior data root) ⊕ (Fin 6 ⊕ Fin 6)
abbrev ModelDart := ModelInterior data root ⊕ (Fin 3 ⊕ Fin 3)
abbrev F := realization data root cubic closing

def outsideDarts : (OutsideInterior data root ⊕ L0BlueWindow.Contact) ≃
    RetainedDart data.toRotationSystem (fun v => ¬sourceKeep data root v) :=
  (Equiv.sumCongr (Equiv.refl _) (L0BlueSourceNative.contactPorts data root cubic closing injective exposed)).trans
    (retainedDartEquivInternalSumBoundary data.toRotationSystem (fun v => ¬sourceKeep data root v)).symm

def rawVertex : Fin 9 ⊕ OutsideVertex data root → V :=
  Sum.elim (fun v => vertex data root (localVertex v)) Subtype.val

theorem outside_kept (v : V) (outside : ¬sourceKeep data root v) : nativeKeep data root v := by
  intro inside
  obtain ⟨w,_,same⟩ := Finset.mem_image.mp inside
  apply outside
  rw [← same]
  exact L0BlueSourcePatch.vertex_kept data root _

include injective in
theorem rawVertex_kept (v : Fin 9 ⊕ OutsideVertex data root) : nativeKeep data root (rawVertex data root v) := by
  cases v with
  | inl i => exact (L0RedClosingExchange.kept data root injective _).mpr (local_kept i)
  | inr v => exact outside_kept data root v.val v.property

include injective in
theorem rawVertex_injective : Function.Injective (rawVertex data root) := by
  rintro (a|a) (b|b) same
  · exact congrArg Sum.inl (local_vertex_injective (injective same))
  · exfalso
    change vertex data root (localVertex a) = b.val at same
    exact b.property (same ▸ L0BlueSourcePatch.vertex_kept data root (localVertex a))
  · exfalso
    change a.val = vertex data root (localVertex b) at same
    exact a.property (same.symm ▸ L0BlueSourcePatch.vertex_kept data root (localVertex b))
  · exact congrArg Sum.inr (Subtype.ext same)

include cubic closing injective in
theorem rawVertex_surjective : ∀ v, nativeKeep data root v → ∃ w, rawVertex data root w=v := by
  classical
  intro v kept
  by_cases inside : sourceKeep data root v
  · obtain ⟨j,same⟩ := (L0BlueSourcePatch.keep_iff data root cubic closing v).mp inside
    change vertex data root j = _ at same
    have jkeep : L0RedClosingExchange.slotKeep j :=
      (L0RedClosingExchange.kept data root injective j).mp (same.symm ▸ kept)
    obtain ⟨i,ij⟩ := local_vertex_covers j jkeep
    exact ⟨.inl i,(congrArg (vertex data root) ij).trans same⟩
  · exact ⟨.inr ⟨v,inside⟩,rfl⟩

def vertices : (Fin 9 ⊕ OutsideVertex data root) ≃ {v // nativeKeep data root v} :=
  Equiv.ofBijective (fun v => ⟨rawVertex data root v,rawVertex_kept data root injective v⟩) ⟨by
    intro a b same
    exact rawVertex_injective data root injective (congrArg Subtype.val same),by
    intro v
    obtain ⟨w,same⟩ := rawVertex_surjective data root cubic closing injective v.val v.property
    exact ⟨w,Subtype.ext same⟩⟩

def raw : ModelDart data root → G.Dart
  | .inl (.inl (.inl i)) => (F data root cubic closing).dart (localSlot (.inl i))
  | .inl (.inl (.inr i)) => i.val.val
  | .inl (.inr (.inl j)) => (F data root cubic closing).dart (localSlot (.inr (.inr j)))
  | .inl (.inr (.inr j)) => (L0BlueSourceNative.contactPorts data root cubic closing injective exposed (.inl j)).val.val
  | .inr (.inl x) => (F data root cubic closing).dart (localSlot (.inr (.inl x)))
  | .inr (.inr z) => (L0BlueSourceNative.contactPorts data root cubic closing injective exposed (.inr z)).val.val

theorem raw_left (d : L0BlueWindow.LocalDart) : raw data root cubic closing injective exposed (emb₁ d) =
    (F data root cubic closing).dart (localSlot d) := by rcases d with i|(p|q) <;> rfl

theorem raw_right (d : OutsideInterior data root ⊕ L0BlueWindow.Contact) :
    raw data root cubic closing injective exposed (emb₂ d) =
      (outsideDarts data root cubic closing injective exposed d).val := by rcases d with i|(p|q) <;> rfl

theorem raw_vertex (d : ModelDart data root) :
    rawVertex data root ((Model data root cubic closing injective exposed).vert d) =
      (raw data root cubic closing injective exposed d).fst := by
  rcases emb_surjective d with ⟨a,rfl⟩|⟨b,rfl⟩
  · rw [raw_left]
    rw [show (Model data root cubic closing injective exposed).vert (emb₁ a) =
      Sum.inl (L0BlueWindow.patch.vert a) from vert_emb₁ _ _ a]
    change vertex data root (localVertex (L0BlueWindow.patch.vert a)) = ((F data root cubic closing).dart (localSlot a)).fst
    rw [(F data root cubic closing).fst,local_slot_vertex]
    rfl
  · rcases b with i|(p|q) <;> rfl

include injective in
theorem raw_kept (d : ModelDart data root) : nativeKeep data root (raw data root cubic closing injective exposed d).fst :=
  (raw_vertex data root cubic closing injective exposed d) ▸
    rawVertex_kept data root injective ((Model data root cubic closing injective exposed).vert d)

include injective in
theorem raw_injective : Function.Injective (raw data root cubic closing injective exposed) := by
  intro a b same
  rcases emb_surjective a with ⟨x,rfl⟩|⟨x,rfl⟩ <;>
    rcases emb_surjective b with ⟨y,rfl⟩|⟨y,rfl⟩
  · rw [raw_left,raw_left] at same
    exact congrArg emb₁ (local_slot_injective ((F data root cubic closing).dart_injective injective same))
  · rw [raw_left,raw_right] at same
    exfalso
    have inside : sourceKeep data root ((F data root cubic closing).dart (localSlot x)).fst := by
      rw [(F data root cubic closing).fst]
      exact L0BlueSourcePatch.vertex_kept data root (localSlot x).1
    have outside := (outsideDarts data root cubic closing injective exposed y).property
    change ¬sourceKeep data root (outsideDarts data root cubic closing injective exposed y).val.fst at outside
    rw [← same] at outside
    exact outside inside
  · rw [raw_right,raw_left] at same
    exfalso
    have inside : sourceKeep data root ((F data root cubic closing).dart (localSlot y)).fst := by
      rw [(F data root cubic closing).fst]
      exact L0BlueSourcePatch.vertex_kept data root (localSlot y).1
    have outside := (outsideDarts data root cubic closing injective exposed x).property
    change ¬sourceKeep data root (outsideDarts data root cubic closing injective exposed x).val.fst at outside
    rw [same] at outside
    exact outside inside
  · rw [raw_right,raw_right] at same
    exact congrArg emb₂ ((outsideDarts data root cubic closing injective exposed).injective (Subtype.ext same))

include injective in
theorem raw_surjective : ∀ d : RetainedDart data.toRotationSystem (nativeKeep data root),
    ∃ w, raw data root cubic closing injective exposed w=d.val := by
  classical
  intro d
  by_cases inside : sourceKeep data root d.val.fst
  · obtain ⟨j,same⟩ := (L0BlueSourcePatch.keep_iff data root cubic closing d.val.fst).mp inside
    change vertex data root j = _ at same
    have jkeep : L0RedClosingExchange.slotKeep j :=
      (L0RedClosingExchange.kept data root injective j).mp (same.symm ▸ d.property)
    obtain ⟨s,hs⟩ := (F data root cubic closing).slots_surjective j d.val same.symm
    obtain ⟨x,hx⟩ := local_slot_covers j s jkeep
    refine ⟨emb₁ x,?_⟩
    rw [raw_left,hx]
    exact hs
  · let actual : RetainedDart data.toRotationSystem (fun v => ¬sourceKeep data root v) := ⟨d.val,inside⟩
    refine ⟨emb₂ ((outsideDarts data root cubic closing injective exposed).symm actual),?_⟩
    rw [raw_right,Equiv.apply_symm_apply]

def darts : ModelDart data root ≃ RetainedDart data.toRotationSystem (nativeKeep data root) :=
  Equiv.ofBijective (fun d => ⟨raw data root cubic closing injective exposed d,
    raw_kept data root cubic closing injective exposed d⟩) ⟨by
      intro a b same
      exact raw_injective data root cubic closing injective exposed (congrArg Subtype.val same),by
      intro d
      obtain ⟨w,same⟩ := raw_surjective data root cubic closing injective exposed d
      exact ⟨w,Subtype.ext same⟩⟩


theorem raw_alpha (i : ModelInterior data root) :
    raw data root cubic closing injective exposed (.inl ((Model data root cubic closing injective exposed).alpha i)) =
      (raw data root cubic closing injective exposed (.inl i)).symm := by
  rcases i with (i|k)|(j|j)
  · exact ((F data root cubic closing).flip_eq _ _ (local_flip i)).symm
  · rfl
  · change (L0BlueSourceNative.ports data root cubic closing injective exposed (j.castLE (by decide))).val.val =
      ((F data root cubic closing).dart (L0BlueSourcePatch.port (j.castLE (by decide)))).symm
    exact L0BlueSourceNative.ports_val data root cubic closing injective exposed _
  · change (F data root cubic closing).dart (L0BlueSourcePatch.port (j.castLE (by decide))) =
      (L0BlueSourceNative.ports data root cubic closing injective exposed (j.castLE (by decide))).val.val.symm
    rw [L0BlueSourceNative.ports_val]
    exact (SimpleGraph.Dart.symm_symm _).symm

theorem raw_boundary (p : Fin 3 ⊕ Fin 3) :
    raw data root cubic closing injective exposed (.inr p) =
      ((F data root cubic closing).dart
        (L0RedClosingPath.pathSlot (.inr (L0BlueWindow.nativeOrder.symm p)))).symm := by
  cases p with
  | inl x =>
    have finite : ∀ x : Fin 3, diagram.flip
        (L0RedClosingPath.pathSlot (.inr (L0BlueWindow.nativeOrder.symm (.inl x)))) =
          some (localSlot (.inr (.inl x))) := by decide +kernel
    exact ((F data root cubic closing).flip_eq _ _ (finite x)).symm
  | inr z =>
    change (L0BlueSourceNative.ports data root cubic closing injective exposed
      (L0BlueWindow.contactOrder (.inr z))).val.val = _
    rw [L0BlueSourceNative.ports_val]
    have finite : ∀ z : Fin 3, L0BlueSourcePatch.coordinates (.inr (L0BlueWindow.contactOrder (.inr z))) =
        L0RedClosingPath.pathSlot (.inr (L0BlueWindow.nativeOrder.symm (.inr z))) := by decide +kernel
    exact congrArg (fun d => ((F data root cubic closing).dart d).symm) (finite z)

include injective in
theorem raw_boundary_deleted (p : Fin 3 ⊕ Fin 3) :
    ¬ nativeKeep data root (raw data root cubic closing injective exposed (.inr p)).snd := by
  rw [raw_boundary]
  change ¬ nativeKeep data root ((F data root cubic closing).dart
    (L0RedClosingPath.pathSlot (.inr (L0BlueWindow.nativeOrder.symm p)))).fst
  rw [(F data root cubic closing).fst]
  have finite : ∀ p : Fin 6, ¬ L0RedClosingExchange.slotKeep (L0RedClosingPath.pathSlot (.inr p)).1 := by decide +kernel
  exact fun h => finite _ ((L0RedClosingExchange.kept data root injective _).mp h)

variable (triangles : Realization.TriangleFree (G := G)) (squares : Realization.FourCycleFree (G := G))
abbrev native := L0RedClosingPath.native data root cubic closing injective triangles squares
abbrev nativeOrder := L0RedClosingPath.ports data root cubic closing injective triangles squares

def iso : PortTangleKempeIsomorphism.Iso (Model data root cubic closing injective exposed)
    (native data root cubic closing injective triangles squares) := by
  apply PortTangleKempeIsomorphism.ofRetainedDarts (Model data root cubic closing injective exposed)
    data.toRotationSystem (nativeKeep data root)
    (L0RedClosingPath.outer data root cubic closing injective triangles squares)
    (vertices data root cubic closing injective) (darts data root cubic closing injective exposed)
  · intro i
    change nativeKeep data root (raw data root cubic closing injective exposed (.inl i)).snd
    have ends : (raw data root cubic closing injective exposed
        (.inl ((Model data root cubic closing injective exposed).alpha i))).fst =
          (raw data root cubic closing injective exposed (.inl i)).snd :=
      congrArg (fun d : G.Dart => d.fst) (raw_alpha data root cubic closing injective exposed i)
    rw [← ends]
    exact raw_kept data root cubic closing injective exposed _
  · exact raw_boundary_deleted data root cubic closing injective exposed
  · intro i
    exact raw_alpha data root cubic closing injective exposed i
  · intro d
    apply Subtype.ext
    exact raw_vertex data root cubic closing injective exposed d

theorem iso_dart (d : ModelDart data root) :
    ambientDart data (nativeKeep data root)
      ((iso data root cubic closing injective exposed triangles squares).darts d) =
        raw data root cubic closing injective exposed d := by cases d <;> rfl

theorem iso_boundary (p : Fin 6) :
    (iso data root cubic closing injective exposed triangles squares).boundary (L0BlueWindow.nativeOrder p) =
      nativeOrder data root cubic closing injective triangles squares p := by
  apply Subtype.ext
  apply Subtype.ext
  change raw data root cubic closing injective exposed (.inr (L0BlueWindow.nativeOrder p)) =
    (nativeOrder data root cubic closing injective triangles squares p).val.val
  rw [raw_boundary,L0RedClosingPath.ports_val]
  simp only [Equiv.symm_apply_apply]
  rfl


theorem iso_ordered_word (c : Coloring (Model data root cubic closing injective exposed)) :
    L0RimCoclosure.orderedWord (nativeOrder data root cubic closing injective triangles squares)
      ((iso data root cubic closing injective exposed triangles squares).map c) =
        L0RimCoclosure.orderedWord L0BlueWindow.nativeOrder c := by
  funext p
  change ((iso data root cubic closing injective exposed triangles squares).map c).color
    (.inr (nativeOrder data root cubic closing injective triangles squares p)) = _
  rw [← iso_boundary data root cubic closing injective exposed triangles squares p]
  exact (iso data root cubic closing injective exposed triangles squares).map_dart c (.inr (L0BlueWindow.nativeOrder p))

def pathBoundaryData : GoertzelV24CyclicBondBoundary.CyclicBondBoundaryData data.toRotationSystem
    (L0RedClosingPath.insideKeep data root) where
  length := 6
  two_le_length := by decide
  order := (L0RedClosingPath.occurrence data root cubic closing injective triangles squares).boundary
  successor_eq := by
    let e := L0RedClosingPath.occurrence data root cubic closing injective triangles squares
    have code := e.returnCode
    rw [OpenTangleVertexSideReturn.returnCode_eq] at code
    change e.boundary.permCongr (finRotate 6) =
      GoertzelV24RetainedRegionBoundaryOrder.retainedRegionBoundarySuccessor data.toRotationSystem (L0RedClosingPath.insideKeep data root)
    apply Equiv.ext
    intro b
    obtain ⟨p,rfl⟩ := e.boundary.surjective b
    have result := congrArg (fun f => f (e.boundary p)) code
    simpa only [Equiv.permCongr_apply,Equiv.symm_apply_apply,FullereneL0Geometry.tree_return,finRotate_apply] using result

/-- The same complementary-shore theorem supplies the original six-port
finishing guard. Only the connected path-side occurrence is used. -/
theorem native_noncrossing
    (sphere : GoertzelV24OrbitFaceCurvatureBulk.OrbitSphericalCubicMapData data.toRotationSystem)
    (two : GoertzelV24OrbitFaceTwoSided.OrbitFacesTwoSided data.toRotationSystem)
    (connected : G.Connected)
    (rotation : GoertzelV24FaceDualConnectedness.VertexRotationCyclic data.toRotationSystem)
    (dual : (interiorDualGraph
      (GoertzelV24FaceOrbitIncidence.orbitFaceBoundary data.toRotationSystem)
      (Finset.univ : Finset (GoertzelV24FaceOrbitIncidence.OrbitFace data.toRotationSystem))).Connected)
    (c : Coloring (native data root cubic closing injective triangles squares)) (proper : IsProper c) pair :
    Compositional.CyclicBoundaryMatching.IsNoncrossingMatching
      (GoertzelV24PhysicalKempeNoncrossingClosure.orderedPhysicalMate
        (nativeOrder data root cubic closing injective triangles squares)
        (native data root cubic closing injective triangles squares)
        (Compositional.CyclicBoundaryMatching.isCubic_vertexSidePortTangle data (nativeKeep data root)
          (L0RedClosingPath.outer data root cubic closing injective triangles squares) sphere.cubic) c proper pair) := by
  let bd := pathBoundaryData data root cubic closing injective triangles squares
  have conn := OpenTangleVertexSideReturn.induce_connected data.toRotationSystem
    (L0RedClosingPath.insideKeep data root)
    (L0RedClosingPath.inside data root cubic closing injective)
    ((L0RedClosingPath.occurrence data root cubic closing injective triangles squares).connected FullereneL0Geometry.tree_connected)
  have insideConnected : (G.induce {v | L0RedClosingPath.insideKeep data root v}).Connected := by
    simpa only [GoertzelV24SimpleGraphFaceDualConnectedness.rotationPrimalGraph_toRotationSystem_eq] using conn
  have complement : (fun v => ¬L0RedClosingPath.insideKeep data root v) = nativeKeep data root := by
    funext v
    apply propext
    simp only [L0RedClosingPath.insideKeep,GoertzelV24ComplementaryShoreBoundaryOrder.deletedSideKeep,
      nativeKeep,L0RedClosingPath.keep,deletedRegionKeep,not_not]
  have reads (p : Fin 6) : (nativeOrder data root cubic closing injective triangles squares p).val.val =
      data.toRotationSystem.alpha (bd.order p).val.val := by
    change (nativeOrder data root cubic closing injective triangles squares p).val.val =
      (dart data root (L0RedClosingPath.pathSlot (.inr p))).symm
    exact L0RedClosingPath.ports_val data root cubic closing injective triangles squares p
  exact ComplementaryShoreKempeNoncrossing.physical_mate_in_opposite_coordinates data
    (L0RedClosingPath.insideKeep data root) two dual connected sphere sphere.cubic rotation insideConnected bd
    (nativeKeep data root) complement (nativeOrder data root cubic closing injective triangles squares) reads
    (L0RedClosingPath.outer data root cubic closing injective triangles squares) c proper pair

end
end Mettapedia.GraphTheory.FourColor.L0BlueWindowNativeIso
