import MettapediaFourColor.FiniteStarRotation
import MettapediaFourColor.PairedTerminalWheelAdmitted
import MettapediaFourColor.NativeEarBatchSupply

/-!
# Actual joint ear deletion followed by the paired terminal operation

The literal data specifies complete cyclic stars, not colourings. The
rotation, triangular faces and spherical Euler identity are checked
independently of the colouring reconstruction.
-/
namespace FourColor.FourEarTerminalContinuation
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness EulerianSphere ExceptionalOverlap

noncomputable section
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

abbrev V := Fin 41

def encodedRow (v : V) : ByteArray :=
  match v.val with
  | 0 => ByteArray.mk #[1, 10, 5, 40, 9, 4, 39, 8, 3, 38, 7, 2, 37, 6]
  | 1 => ByteArray.mk #[0, 6, 27, 17, 36, 10]
  | 2 => ByteArray.mk #[0, 7, 29, 28, 6, 37]
  | 3 => ByteArray.mk #[0, 8, 31, 30, 7, 38]
  | 4 => ByteArray.mk #[0, 9, 33, 32, 8, 39]
  | 5 => ByteArray.mk #[0, 10, 35, 34, 9, 40]
  | 6 => ByteArray.mk #[0, 37, 2, 28, 27, 1]
  | 7 => ByteArray.mk #[0, 38, 3, 30, 29, 2]
  | 8 => ByteArray.mk #[0, 39, 4, 32, 31, 3]
  | 9 => ByteArray.mk #[0, 40, 5, 34, 33, 4]
  | 10 => ByteArray.mk #[0, 1, 36, 35, 5]
  | 11 => ByteArray.mk #[12, 13, 14, 15, 16]
  | 12 => ByteArray.mk #[11, 16, 26, 17, 22, 13]
  | 13 => ByteArray.mk #[11, 12, 22, 18, 23, 14]
  | 14 => ByteArray.mk #[11, 13, 23, 19, 24, 15]
  | 15 => ByteArray.mk #[11, 14, 24, 20, 25, 16]
  | 16 => ByteArray.mk #[11, 15, 25, 21, 26, 12]
  | 17 => ByteArray.mk #[1, 27, 22, 12, 26, 36]
  | 18 => ByteArray.mk #[13, 22, 28, 29, 23]
  | 19 => ByteArray.mk #[14, 23, 30, 31, 24]
  | 20 => ByteArray.mk #[15, 24, 32, 33, 25]
  | 21 => ByteArray.mk #[16, 25, 34, 35, 26]
  | 22 => ByteArray.mk #[12, 17, 27, 28, 18, 13]
  | 23 => ByteArray.mk #[13, 18, 29, 30, 19, 14]
  | 24 => ByteArray.mk #[14, 19, 31, 32, 20, 15]
  | 25 => ByteArray.mk #[15, 20, 33, 34, 21, 16]
  | 26 => ByteArray.mk #[12, 16, 21, 35, 36, 17]
  | 27 => ByteArray.mk #[1, 6, 28, 22, 17]
  | 28 => ByteArray.mk #[2, 29, 18, 22, 27, 6]
  | 29 => ByteArray.mk #[2, 7, 30, 23, 18, 28]
  | 30 => ByteArray.mk #[3, 31, 19, 23, 29, 7]
  | 31 => ByteArray.mk #[3, 8, 32, 24, 19, 30]
  | 32 => ByteArray.mk #[4, 33, 20, 24, 31, 8]
  | 33 => ByteArray.mk #[4, 9, 34, 25, 20, 32]
  | 34 => ByteArray.mk #[5, 35, 21, 25, 33, 9]
  | 35 => ByteArray.mk #[5, 10, 36, 26, 21, 34]
  | 36 => ByteArray.mk #[1, 17, 26, 35, 10]
  | 37 => ByteArray.mk #[0, 2, 6]
  | 38 => ByteArray.mk #[0, 3, 7]
  | 39 => ByteArray.mk #[0, 4, 8]
  | 40 => ByteArray.mk #[0, 5, 9]
  | _ => ByteArray.empty

def star (v : V) : List V :=
  (encodedRow v).data.toList.map fun b => ⟨b.toNat % 41, by omega⟩

theorem symmetric : ∀ u v : V, v ∈ star u → u ∈ star v := by decide +kernel
theorem loopless : ∀ v : V, v ∉ star v := by decide +kernel
theorem nodup : ∀ v : V, (star v).Nodup := by decide +kernel

def graph := FiniteStarRotation.graph star symmetric loopless
instance : DecidableRel graph.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∈ star _))
instance : graph.LocallyFinite := fun v => Subtype.fintype (fun w => graph.Adj v w)

theorem steps : FiniteStarRotation.Steps star := by
  unfold FiniteStarRotation.Steps
  decide +kernel

def outer : graph.Dart := ⟨(0,5), by decide +kernel⟩
def rotation := FiniteStarRotation.rotation star symmetric loopless steps outer

theorem reaches : ∀ u : V, (star u).all (fun v => (star u).all (fun w =>
    decide (FiniteStarRotation.walk star u
      (((star u).idxOf w + (star u).length - (star u).idxOf v) %
        (star u).length) v = w))) = true := by
  intro u
  fin_cases u <;> decide +kernel

theorem cyclic : rotation.IsVertexwiseCyclic :=
  FiniteStarRotation.cyclic star symmetric loopless steps outer reaches

theorem triangular : Triangular rotation := by unfold Triangular; decide +kernel

def parent : V → V := ![
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 17, 23,
  24, 25, 26, 1, 29, 31, 33, 35, 28, 30, 32, 34, 35, 6,
  2, 7, 3, 8, 4, 9, 5, 5, 1, 0, 0, 0, 0]
def rank : V → ℕ := ![
  0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 4, 3, 4,
  4, 4, 4, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2,
  2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]

theorem descending : ∀ v : V, v ≠ 0 → parent v ∈ star v ∧ rank (parent v) < rank v :=
  by decide +kernel

theorem connected : graph.Connected :=
  FiniteStarRotation.connected star symmetric loopless 0 parent rank descending

theorem degree_length (v : V) : graph.degree v = (star v).length :=
  FiniteStarRotation.degree_eq_length star symmetric loopless nodup v

theorem darts : Fintype.card graph.Dart = 234 := by
  calc
    _ = ∑ v : V, graph.degree v := graph.dart_card_eq_sum_degrees
    _ = ∑ v : V, (star v).length := Finset.sum_congr rfl (fun v _ => degree_length v)
    _ = _ := by decide +kernel

theorem sphere : SphericalSixStarSupply.Sphere graph rotation :=
  TriangularRotationSphere.of_dart_count rotation triangular connected cyclic
    (by change Fintype.card graph.Dart + 12 = 6 * Fintype.card V; rw [darts]; decide)

def core : V := 0

theorem native_degree (v : V) : degree rotation.toRotationSystem v = graph.degree v :=
  EulerianSimpleColouring.degree graph rotation v

theorem native_primal : rotationPrimalGraph rotation.toRotationSystem = graph :=
  EulerianSimpleColouring.primal graph rotation

theorem minimum : ∀ v, 3 ≤ graph.degree v := by
  simp_rw [degree_length]
  decide +kernel

theorem upper : ∀ v, v ≠ core → graph.degree v ≤ 6 := by
  simp_rw [degree_length]
  decide +kernel

theorem remote : ∀ v, v ≠ core → ¬ graph.Adj core v → 5 ≤ graph.degree v := by
  simp_rw [degree_length]
  decide +kernel

theorem odd_exact : (NativeCoreParity.oddOutside rotation.toRotationSystem core).card = 12 := by
  simp only [NativeCoreParity.oddOutside, native_degree, degree_length]
  decide +kernel

theorem low : ∃ v, graph.Adj core v ∧ graph.degree v ≤ 4 := by
  simp_rw [degree_length]
  decide +kernel

theorem core_degree : degree rotation.toRotationSystem core = 14 := by
  rw [native_degree,degree_length]
  decide +kernel

def removed : Finset V := {37,38,39,40}

theorem ear_degrees : ∀ v ∈ removed, degree rotation.toRotationSystem v = 3 := by
  simp_rw [native_degree,degree_length]
  decide +kernel

theorem independent : ∀ u ∈ removed, ∀ v ∈ removed,
    ¬ (rotationPrimalGraph rotation.toRotationSystem).Adj u v := by
  rw [native_primal]
  decide +kernel

def projection : V → PairedTerminalWheelControl.V := ![
  0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13,
  14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27,
  28, 29, 30, 31, 32, 33, 34, 35, 36, 0, 0, 0, 0]

def coordinates : PairedTerminalWheelControl.V → V := ![
  0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13,
  14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27,
  28, 29, 30, 31, 32, 33, 34, 35, 36]

theorem coordinates_exact : ∀ v, projection (coordinates v) = v := by decide +kernel

theorem kept_coordinates : ∀ v, coordinates v ∉ removed := by decide +kernel

theorem projected_edges : ∀ u v : V, graph.Adj u v → u ∉ removed → v ∉ removed →
    PairedTerminalWheelControl.graph.Adj (projection u) (projection v) := by decide +kernel

theorem lifted_edges : ∀ u v : PairedTerminalWheelControl.V,
  PairedTerminalWheelControl.graph.Adj u v →
    graph.Adj (coordinates u) (coordinates v) := by decide +kernel

theorem reconstruct (C : PairedTerminalWheelControl.graph.Coloring (Fin 4)) :
    ∃ full : graph.Coloring (Fin 4), ∀ v, full (coordinates v) = C v := by
  obtain ⟨F⟩ := NativeEarBatch.supplied rotation.toRotationSystem removed
    (EulerianSphere.ofSimple rotation sphere) ear_degrees independent
  let field : (rotationPrimalGraph F.map).Coloring (Fin 4) :=
    .mk (fun v => C (projection (F.vertexMap v))) (by
      intro u v edge
      apply C.valid
      have old := (F.adjacency u v).mp edge
      rw [native_primal] at old
      exact projected_edges _ _ old (F.survives u) (F.survives v))
  obtain ⟨full,kept⟩ := F.reconstruct field
  let result : graph.Coloring (Fin 4) := .mk full (by
    intro u v edge
    apply full.valid
    rwa [native_primal])
  refine ⟨result,?_⟩
  intro v
  obtain ⟨w,same⟩ := F.covers (coordinates v) (kept_coordinates v)
  change full (coordinates v) = C v
  rw [← same,kept w]
  change C (projection (F.vertexMap w)) = C v
  rw [same,coordinates_exact]

def retainedDart (d : PairedTerminalWheelControl.graph.Dart) : graph.Dart :=
  ⟨(coordinates d.fst,coordinates d.snd),lifted_edges d.fst d.snd d.adj⟩

theorem retained_dart_injective : Function.Injective retainedDart := by
  intro a b same
  apply SimpleGraph.Dart.ext
  have values := congrArg (fun d : graph.Dart => (projection d.fst,projection d.snd)) same
  simpa only [retainedDart,coordinates_exact] using values

theorem retained_dart_edge (d : PairedTerminalWheelControl.graph.Dart) :
    retainedDart d.symm = (retainedDart d).symm := by
  apply SimpleGraph.Dart.ext
  rfl

def dartProjection (d : PairedTerminalWheelAdmitted.graph.Dart) : graph.Dart :=
  retainedDart (PairedTerminalWheelAdmitted.dartProjection d)

theorem dart_projection_injective : Function.Injective dartProjection :=
  retained_dart_injective.comp PairedTerminalWheelAdmitted.dart_projection_injective

theorem dart_projection_edge (d : PairedTerminalWheelAdmitted.graph.Dart) :
    dartProjection d.symm = (dartProjection d).symm := by
  simp only [dartProjection,PairedTerminalWheelAdmitted.dart_projection_edge,retained_dart_edge]

theorem strict_darts : Nat.card PairedTerminalWheelAdmitted.rotation.toRotationSystem.D <
    Nat.card rotation.toRotationSystem.D := by
  change Nat.card PairedTerminalWheelAdmitted.graph.Dart < Nat.card graph.Dart
  simp only [Nat.card_eq_fintype_card,PairedTerminalWheelAdmitted.darts,darts]
  decide

theorem from_child (C : PairedTerminalWheelAdmitted.graph.Coloring Color) : graph.Colorable 4 := by
  obtain ⟨full⟩ := PairedTerminalWheelAdmitted.reconstruct C
  obtain ⟨restored,_⟩ := reconstruct full
  exact ⟨restored⟩

theorem operation : Function.Injective dartProjection ∧
    (∀ d : PairedTerminalWheelAdmitted.graph.Dart, dartProjection d.symm = (dartProjection
      d).symm) ∧
    Nat.card PairedTerminalWheelAdmitted.rotation.toRotationSystem.D <
      Nat.card rotation.toRotationSystem.D ∧
    ∀ _colour : PairedTerminalWheelAdmitted.graph.Coloring Color, graph.Colorable 4 :=
  ⟨dart_projection_injective,dart_projection_edge,strict_darts,from_child⟩

theorem supplied (smaller : NativeTwoSeamContinuation.Smaller rotation.toRotationSystem) :
    graph.Colorable 4 := by
  have colour := smaller PairedTerminalWheelAdmitted.rotation.toRotationSystem
    PairedTerminalWheelAdmitted.core
    (EulerianSphere.ofSimple PairedTerminalWheelAdmitted.rotation
      PairedTerminalWheelAdmitted.sphere)
    (by simpa only [PairedTerminalWheelAdmitted.native_degree] using
      PairedTerminalWheelAdmitted.minimum)
    (by simpa only [PairedTerminalWheelAdmitted.native_degree] using
      PairedTerminalWheelAdmitted.upper)
    (by simpa only
      [PairedTerminalWheelAdmitted.native_primal,PairedTerminalWheelAdmitted.native_degree]
      using PairedTerminalWheelAdmitted.remote) PairedTerminalWheelAdmitted.odd_budget
    (by simpa only
      [PairedTerminalWheelAdmitted.native_primal,PairedTerminalWheelAdmitted.native_degree]
      using PairedTerminalWheelAdmitted.low) strict_darts
  have old : PairedTerminalWheelAdmitted.graph.Colorable 4 := by
    simpa only [PairedTerminalWheelAdmitted.native_primal] using colour
  let e : Color ≃ Fin 4 := Fintype.equivFinOfCardEq (by decide : Fintype.card Color = 4)
  exact from_child (PairedTerminalWheelAdmitted.graph.recolorOfEmbedding e.symm.toEmbedding
    old.some)

end
end FourColor.FourEarTerminalContinuation
