import MettapediaFourColor.NativeTightEightCutGeometry
import MettapediaFourColor.LocalWheelOpenBoundary

/-!
# A geometrically supplied matched wheel after four native ears

Only induced five-cycles through the actual eight-valent core require
fillings. The local geometry supplies every such filling independently
of colourability. Four alternating pairs give at most four distinct free
vertices. The actual planar wheel quotient reconstructs one complete
source colouring and has strictly fewer original darts.
-/
namespace FourColor.NativeTightEightWheelSupply

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere NativeThreeFringeSupply
open NativeJointEarSupply NativeTightEarInterface

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

def pairs : Finset (EvenWheelBoundaryReading.Index 3) := {0,2,4,6}

theorem paired (i : EvenWheelBoundaryReading.Index 3) : i ∈ pairs ∨ i - 1 ∈ pairs := by
  fin_cases i <;> decide

theorem disjoint (i : EvenWheelBoundaryReading.Index 3) (member : i ∈ pairs) :
    i + 1 ∉ pairs := by
  fin_cases i <;> simp_all [pairs]

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (core : V) (geometry : Geometry R)
  (degrees : ∀ v, v ≠ core → degree R v = 3 ∨ degree R v = 5 ∨ degree R v = 6)
  (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
  (isolated : ∀ v, v ≠ core → degree R v = 3 → ∀ w, w ≠ core →
    (rotationPrimalGraph R).Adj v w → degree R w = 6)
  (noPair : ∀ d ∈ marked R core, R.rho (R.rho d) ∉ marked R core)
  (tight : (NativeCoreParity.oddOutside R core).card = (threes R core).card + 6)
  (noShared : ¬ Shared R core) (away : NativeSimpleCore.Away R core)
  (F : NativeEarBatch.Form R (threes R core))

abbrev simple := NativeSimpleEarBatch.tight R core geometry degrees remote isolated noPair
  tight noShared away F

local notation "G" => rotationPrimalGraph F.map
local notation "source" => NativeSimpleRealization.data F.map
  (simple R core geometry degrees remote isolated noPair tight noShared away F)

theorem triangular : ExceptionalOverlap.Triangular (source) := by
  intro d
  exact EulerianDartGeometry.triangular (source).toRotationSystem
    (EulerianSphere.ofSimple (source) (NativeSimpleRealization.sphere F.map
      (simple R core geometry degrees remote isolated noPair tight noShared away F) F.geometry)) d

local notation "tri" => triangular R core geometry degrees remote isolated noPair tight
  noShared away F

include geometry degrees remote isolated noPair tight noShared away in
theorem supplied (four : (threes R core).card = 4) :
    (rotationPrimalGraph R).Colorable 4 ∨
      ∃ P : MatchedWheelOccurrence.Data (G),
      P.n + 2 = 8 ∧ P.hub = NativeTightEarBatch.marker R core F ∧
      (∀ i, (G).degree (P.petal i) = 5) ∧
      (Finset.univ.image P.free).card ≤ 4 ∧
      ((G).induce (JointWheelExterior.boundary (CoreWheelRemote.family P) ())).Connected ∧
      ∃ N : MatchedWheelFacialNormalization.Form (source) (tri) P,
      let _ : Finite N.Dart := N.finite
      let _ : Fintype N.Dart := Fintype.ofFinite _
      let _ : DecidableEq N.Dart := N.decEq
      ∃ point : N.Dart,
        CoreWheelRemote.quotient P (N.projection point).val.fst =
          CoreWheelRemote.quotient P (P.free 0) ∧
        CoreWheelRemote.quotient P (N.projection (N.map.edge point)).val.fst =
          CoreWheelRemote.quotient P P.hub ∧
        Geometry (NativeTriangularRealization.rotation N.toForm point) ∧
        Nat.card (NativeTriangularRealization.rotation N.toForm point).D < Nat.card R.D ∧
        ∀ colour : (rotationPrimalGraph
          (NativeTriangularRealization.rotation N.toForm point)).Coloring (Fin 4),
          ∃ full : (rotationPrimalGraph R).Coloring (Fin 4), ∀ e,
            (∀ j, (N.projection e).val.fst ≠ P.petal j) →
              full (F.vertexMap (N.projection e).val.fst) =
                colour ((NativeTriangularRealization.rotation N.toForm point).vertOf e) := by
  let simple := simple R core geometry degrees remote isolated noPair tight noShared away F
  let spherical := NativeSimpleRealization.sphere F.map simple F.geometry
  let marker := NativeTightEarBatch.marker R core F
  have compare (v : F.Vertex) : (G).degree v = EulerianSphere.degree F.map v :=
    ((G).degree_instance_independent v _ _).trans
      (NativeSimpleRealization.degree F.map simple v)
  obtain ⟨eightCore,outside,_⟩ := NativeTightEightCutGeometry.profile
    R core geometry degrees remote isolated noPair tight noShared away F four
  have lift : (G).Colorable 4 → (rotationPrimalGraph R).Colorable 4 := by
    intro solved
    obtain ⟨full,_⟩ := F.reconstruct solved.some
    exact ⟨full⟩
  obtain ⟨a,atMarker⟩ := EulerianSphere.vertex_surjective F.map F.geometry marker
  let d : (G).Dart := NativeSimpleRealization.dartEquiv F.map simple a
  have atHub : d.fst = marker := atMarker
  have eight : (G).degree d.fst = 3 + 5 := by
    rw [atHub,compare,
      NativeTightEarBatch.core_degree R core geometry degrees remote tight F,four]
  have profile (i : EvenWheelBoundaryReading.Index 3) :
      (G).degree (LocalWheelIndependentHats.petal (source) d i) =
        if i ∈ pairs ∨ i - 1 ∈ pairs then 5 else 6 := by
    rw [ite_eq_left (paired i),compare]
    have adjacent := EvenWheelBoundaryReading.petal_adjacent (source) d i
    rw [atHub] at adjacent
    exact NativeTightEarBatch.neighbour_degree R core geometry degrees remote isolated noPair
      tight noShared F _ adjacent
  let wheel : LocalWheelDomain.Data (source) d.fst := {
    cyclic := spherical.cyclic
    triangular := tri
    triangle_facial := fun a b c ab bc ca => NativeTightEightCutGeometry.triangle_facial
      R core geometry degrees remote isolated noPair tight noShared away F four ab bc ca
    four_cycle_chord := fun a b c e ab bc ce ea ac be =>
      NativeTightEightCutGeometry.four_cycle_chord R core geometry degrees remote isolated
        noPair tight noShared away F four ab bc ce ea ac be
    five_filling := fun C through => NativeTightEightCutGeometry.five_filling
      R core geometry degrees remote isolated noPair tight noShared away F four C
        (by obtain ⟨i,same⟩ := through; exact ⟨i,same.trans atHub⟩)
    minimum_degree := fun v => by
      by_cases same : v = marker
      · rw [same,eightCore]; omega
      · rcases outside v same with five | six <;> omega }
  let P := LocalMatchedWheel.occurrence (source) d wheel eight pairs profile
    (by decide : Even (3 + 5)) disjoint
  have boundary : ((G).induce
      (JointWheelExterior.boundary (CoreWheelRemote.family P) ())).Connected :=
    LocalWheelOpenBoundary.occurrence_boundary (source) d wheel eight pairs profile
      (by decide : Even (3 + 5)) disjoint
  have petalsFive (i : Fin (P.n + 2)) : (G).degree (P.petal i) = 5 := by
    change (G).degree (LocalWheelIndependentHats.petal (source) d i) = 5
    rw [profile,ite_eq_left (paired i)]
  let freeAt : EvenWheelBoundaryReading.Index 3 → F.Vertex := P.free
  have pairedFree (i : EvenWheelBoundaryReading.Index 3) (member : i ∈ pairs) :
      freeAt i = freeAt (i + 1) :=
    congrArg Subtype.val (LocalMatchedWheel.paired_free (source) d wheel eight pairs profile
      disjoint i member)
  have freeCover : Finset.univ.image freeAt ⊆ pairs.image freeAt := by
    intro v member
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp member
    rcases paired i with current | previous
    · exact Finset.mem_image.mpr ⟨i,current,rfl⟩
    · exact Finset.mem_image.mpr ⟨i - 1,previous,by
        simpa only [sub_add_cancel] using pairedFree (i - 1) previous⟩
  have freeBound : (Finset.univ.image freeAt).card ≤ 4 :=
    (Finset.card_le_card freeCover).trans
      ((Finset.card_image_le).trans_eq (by decide : pairs.card = 4))
  rcases MatchedWheelFacialNormalization.supplied (source) (tri) P spherical boundary
      with solved | normalized
  · obtain ⟨C⟩ := solved
    let full := JointWheelReconstruction.reconstruct (CoreWheelRemote.family P)
      (CoreWheelRemote.separated P) C
    exact Or.inl (lift ⟨(G).recolorOfEmbedding
      (Fintype.equivFinOfCardEq (by decide : Fintype.card Color = 4)).toEmbedding full⟩)
  obtain ⟨N⟩ := normalized
  let : Finite N.Dart := N.finite
  let : Fintype N.Dart := Fintype.ofFinite _
  let : DecidableEq N.Dart := N.decEq
  have portAway := JointWheelQuotient.quotient_free_ne_hub
    (CoreWheelRemote.family P) (CoreWheelRemote.separated P) () 0
  have petalLabel : CoreWheelRemote.quotient P (P.petal 0) = CoreWheelRemote.quotient P P.hub :=
    JointWheelQuotient.quotient_petal
      (CoreWheelRemote.family P) (CoreWheelRemote.separated P) () 0
  have portEdge : (CoreWheelRemote.graph P).Adj (CoreWheelRemote.quotient P (P.free 0))
      (CoreWheelRemote.quotient P P.hub) := by
    have edge := SimpleGraph.map_adj_apply' (f := CoreWheelRemote.quotient P)
      (P.free_adj 0).symm (fun same => portAway (same.trans petalLabel))
    change ((G).map (CoreWheelRemote.quotient P)).Adj _ _
    rw [← petalLabel]
    exact edge
  obtain ⟨point,atFree,atCore⟩ := (N.edges _ _).mp portEdge
  have first : Nat.card N.Dart < Nat.card F.map.D := by
    calc
      _ < Nat.card (G).Dart :=
        MatchedWheelFacialNormalization.strict_darts (source) (tri) P N
      _ = Nat.card F.map.D := Nat.card_congr (NativeSimpleRealization.dartEquiv F.map simple).symm
  have positive : (threes R core).Nonempty := Finset.card_pos.mp (by omega)
  have strict := first.trans (NativeEarBatch.strict R (threes R core) F positive)
  refine Or.inr ⟨P,rfl,atHub,petalsFive,freeBound,boundary,N,point,atFree,atCore,
    NativeTriangularRealization.geometry N.toForm point,strict,?_⟩
  intro colour
  let e : Color ≃ Fin 4 := Fintype.equivFinOfCardEq (by decide : Fintype.card Color = 4)
  let oldColour := (rotationPrimalGraph (NativeTriangularRealization.rotation N.toForm point))
    |>.recolorOfEmbedding e.symm.toEmbedding colour
  have proper := NativeTriangularRealization.graph_colouring N.toForm point oldColour
  obtain ⟨C,full,observed,kept⟩ := MatchedWheelFacialNormalization.reconstruct
    (source) (tri) P spherical boundary N _ proper
  let fullFin := (G).recolorOfEmbedding e.toEmbedding full
  obtain ⟨original,shared⟩ := F.reconstruct fullFin
  refine ⟨original,?_⟩
  intro x outside
  calc
    original (F.vertexMap (N.projection x).val.fst) = fullFin (N.projection x).val.fst := shared _
    _ = e (full (N.projection x).val.fst) := rfl
    _ = e (C (CoreWheelRemote.quotient P (N.projection x).val.fst)) :=
      congrArg e (kept _ outside)
    _ = e (e.symm (colour
        ((NativeTriangularRealization.rotation N.toForm point).vertOf x))) :=
      congrArg e (observed x)
    _ = _ := e.apply_symm_apply _

end
end FourColor.NativeTightEightWheelSupply
