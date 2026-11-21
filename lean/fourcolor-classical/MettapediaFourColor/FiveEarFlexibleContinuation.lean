import MettapediaFourColor.FiniteStarRotation
import MettapediaFourColor.FlexibleWheelAdmitted
import MettapediaFourColor.NativeEarBatchSupply

/-!
# Actual joint ear deletion followed by the flexible spoke operation

The literal data specifies complete cyclic stars, not colourings. The
rotation, triangular faces and spherical Euler identity are checked
independently of the colouring reconstruction.
-/
namespace FourColor.FiveEarFlexibleContinuation
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness EulerianSphere ExceptionalOverlap

noncomputable section
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

abbrev V := Fin 45

def encodedRow (v : V) : ByteArray :=
  match v.val with
  | 0 => ByteArray.mk #[17, 27, 44, 26, 25, 43, 24, 23, 42, 22, 21, 41, 20, 19, 40, 18]
  | 1 => ByteArray.mk #[2, 3, 4, 5, 6]
  | 2 => ByteArray.mk #[1, 6, 16, 7, 12, 3]
  | 3 => ByteArray.mk #[1, 2, 12, 8, 13, 4]
  | 4 => ByteArray.mk #[1, 3, 13, 9, 14, 5]
  | 5 => ByteArray.mk #[1, 4, 14, 10, 15, 6]
  | 6 => ByteArray.mk #[1, 5, 15, 11, 16, 2]
  | 7 => ByteArray.mk #[2, 16, 28, 29, 30, 12]
  | 8 => ByteArray.mk #[3, 12, 31, 32, 13]
  | 9 => ByteArray.mk #[4, 13, 33, 34, 35, 14]
  | 10 => ByteArray.mk #[5, 14, 36, 37, 15]
  | 11 => ByteArray.mk #[6, 15, 38, 39, 16]
  | 12 => ByteArray.mk #[2, 7, 30, 31, 8, 3]
  | 13 => ByteArray.mk #[3, 8, 32, 33, 9, 4]
  | 14 => ByteArray.mk #[4, 9, 35, 36, 10, 5]
  | 15 => ByteArray.mk #[5, 10, 37, 38, 11, 6]
  | 16 => ByteArray.mk #[2, 6, 11, 39, 28, 7]
  | 17 => ByteArray.mk #[0, 18, 29, 28, 39, 27]
  | 18 => ByteArray.mk #[0, 40, 19, 30, 29, 17]
  | 19 => ByteArray.mk #[0, 20, 31, 30, 18, 40]
  | 20 => ByteArray.mk #[0, 41, 21, 32, 31, 19]
  | 21 => ByteArray.mk #[0, 22, 33, 32, 20, 41]
  | 22 => ByteArray.mk #[0, 42, 23, 34, 33, 21]
  | 23 => ByteArray.mk #[0, 24, 35, 34, 22, 42]
  | 24 => ByteArray.mk #[0, 43, 25, 36, 35, 23]
  | 25 => ByteArray.mk #[0, 26, 37, 36, 24, 43]
  | 26 => ByteArray.mk #[0, 44, 27, 38, 37, 25]
  | 27 => ByteArray.mk #[0, 17, 39, 38, 26, 44]
  | 28 => ByteArray.mk #[7, 16, 39, 17, 29]
  | 29 => ByteArray.mk #[7, 28, 17, 18, 30]
  | 30 => ByteArray.mk #[7, 29, 18, 19, 31, 12]
  | 31 => ByteArray.mk #[8, 12, 30, 19, 20, 32]
  | 32 => ByteArray.mk #[8, 31, 20, 21, 33, 13]
  | 33 => ByteArray.mk #[9, 13, 32, 21, 22, 34]
  | 34 => ByteArray.mk #[9, 33, 22, 23, 35]
  | 35 => ByteArray.mk #[9, 34, 23, 24, 36, 14]
  | 36 => ByteArray.mk #[10, 14, 35, 24, 25, 37]
  | 37 => ByteArray.mk #[10, 36, 25, 26, 38, 15]
  | 38 => ByteArray.mk #[11, 15, 37, 26, 27, 39]
  | 39 => ByteArray.mk #[11, 38, 27, 17, 28, 16]
  | 40 => ByteArray.mk #[0, 19, 18]
  | 41 => ByteArray.mk #[0, 21, 20]
  | 42 => ByteArray.mk #[0, 23, 22]
  | 43 => ByteArray.mk #[0, 25, 24]
  | 44 => ByteArray.mk #[0, 27, 26]
  | _ => ByteArray.empty

def star (v : V) : List V :=
  (encodedRow v).data.toList.map fun b => ⟨b.toNat % 45, by omega⟩

theorem symmetric : ∀ u v : V, v ∈ star u → u ∈ star v := by decide +kernel
theorem loopless : ∀ v : V, v ∉ star v := by decide +kernel
theorem nodup : ∀ v : V, (star v).Nodup := by decide +kernel

def graph := FiniteStarRotation.graph star symmetric loopless
instance : DecidableRel graph.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∈ star _))
instance : graph.LocallyFinite := fun v => Subtype.fintype (fun w => graph.Adj v w)

theorem steps : FiniteStarRotation.Steps star := by
  unfold FiniteStarRotation.Steps
  decide +kernel

def outer : graph.Dart := ⟨(0,40), by decide +kernel⟩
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
  0, 2, 7, 12, 14, 15, 16, 30, 32, 35, 37, 39, 30, 33,
  36, 38, 28, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  17, 18, 18, 20, 21, 22, 23, 24, 25, 26, 27, 17, 0, 0,
  0, 0, 0]
def rank : V → ℕ := ![
  0, 5, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3,
  3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1,
  1, 1, 1]

theorem descending : ∀ v : V, v ≠ 0 → parent v ∈ star v ∧ rank (parent v) < rank v :=
  by decide +kernel

theorem connected : graph.Connected :=
  FiniteStarRotation.connected star symmetric loopless 0 parent rank descending

theorem degree_length (v : V) : graph.degree v = (star v).length :=
  FiniteStarRotation.degree_eq_length star symmetric loopless nodup v

theorem darts : Fintype.card graph.Dart = 258 := by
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

theorem core_degree : degree rotation.toRotationSystem core = 16 := by
  rw [native_degree,degree_length]
  decide +kernel

def removed : Finset V := {40,41,42,43,44}

theorem ear_degrees : ∀ v ∈ removed, degree rotation.toRotationSystem v = 3 := by
  simp_rw [native_degree,degree_length]
  decide +kernel

theorem independent : ∀ u ∈ removed, ∀ v ∈ removed,
    ¬ (rotationPrimalGraph rotation.toRotationSystem).Adj u v := by
  rw [native_primal]
  decide +kernel

def projection : V → FlexibleWheelControl.V := ![
  0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13,
  14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27,
  28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 0, 0,
  0, 0, 0]

def coordinates : FlexibleWheelControl.V → V := ![
  0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13,
  14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27,
  28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]

theorem coordinates_exact : ∀ v, projection (coordinates v) = v := by decide +kernel

theorem kept_coordinates : ∀ v, coordinates v ∉ removed := by decide +kernel

theorem projected_edges : ∀ u v : V, graph.Adj u v → u ∉ removed → v ∉ removed →
    FlexibleWheelControl.graph.Adj (projection u) (projection v) := by decide +kernel

theorem lifted_edges : ∀ u v : FlexibleWheelControl.V, FlexibleWheelControl.graph.Adj u v →
    graph.Adj (coordinates u) (coordinates v) := by decide +kernel

theorem reconstruct (C : FlexibleWheelControl.graph.Coloring (Fin 4)) :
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

def retainedDart (d : FlexibleWheelControl.graph.Dart) : graph.Dart :=
  ⟨(coordinates d.fst,coordinates d.snd),lifted_edges d.fst d.snd d.adj⟩

theorem retained_dart_injective : Function.Injective retainedDart := by
  intro a b same
  apply SimpleGraph.Dart.ext
  have values := congrArg (fun d : graph.Dart => (projection d.fst,projection d.snd)) same
  simpa only [retainedDart,coordinates_exact] using values

theorem retained_dart_edge (d : FlexibleWheelControl.graph.Dart) :
    retainedDart d.symm = (retainedDart d).symm := by
  apply SimpleGraph.Dart.ext
  rfl

def dartProjection (d : FlexibleWheelAdmitted.graph.Dart) : graph.Dart :=
  retainedDart (FlexibleWheelAdmitted.dartProjection d)

theorem dart_projection_injective : Function.Injective dartProjection :=
  retained_dart_injective.comp FlexibleWheelAdmitted.dart_projection_injective

theorem dart_projection_edge (d : FlexibleWheelAdmitted.graph.Dart) :
    dartProjection d.symm = (dartProjection d).symm := by
  simp only [dartProjection,FlexibleWheelAdmitted.dart_projection_edge,retained_dart_edge]

theorem strict_darts : Nat.card FlexibleWheelAdmitted.rotation.toRotationSystem.D <
    Nat.card rotation.toRotationSystem.D := by
  change Nat.card FlexibleWheelAdmitted.graph.Dart < Nat.card graph.Dart
  simp only [Nat.card_eq_fintype_card,FlexibleWheelAdmitted.darts,darts]
  decide

theorem from_child (C : FlexibleWheelAdmitted.graph.Coloring Color) : graph.Colorable 4 := by
  obtain ⟨full⟩ := FlexibleWheelAdmitted.reconstruct C
  obtain ⟨restored,_⟩ := reconstruct full
  exact ⟨restored⟩

theorem operation : Function.Injective dartProjection ∧
    (∀ d : FlexibleWheelAdmitted.graph.Dart, dartProjection d.symm = (dartProjection d).symm) ∧
    Nat.card FlexibleWheelAdmitted.rotation.toRotationSystem.D <
      Nat.card rotation.toRotationSystem.D ∧
    ∀ _colour : FlexibleWheelAdmitted.graph.Coloring Color, graph.Colorable 4 :=
  ⟨dart_projection_injective,dart_projection_edge,strict_darts,from_child⟩

theorem supplied (smaller : NativeTwoSeamContinuation.Smaller rotation.toRotationSystem) :
    graph.Colorable 4 := by
  have colour := smaller FlexibleWheelAdmitted.rotation.toRotationSystem FlexibleWheelAdmitted.core
    (EulerianSphere.ofSimple FlexibleWheelAdmitted.rotation FlexibleWheelAdmitted.sphere)
    (by simpa only [FlexibleWheelAdmitted.native_degree] using FlexibleWheelAdmitted.minimum)
    (by simpa only [FlexibleWheelAdmitted.native_degree] using FlexibleWheelAdmitted.upper)
    (by simpa only [FlexibleWheelAdmitted.native_primal,FlexibleWheelAdmitted.native_degree]
      using FlexibleWheelAdmitted.remote) FlexibleWheelAdmitted.odd_budget
    (by simpa only [FlexibleWheelAdmitted.native_primal,FlexibleWheelAdmitted.native_degree]
      using FlexibleWheelAdmitted.low) strict_darts
  have old : FlexibleWheelAdmitted.graph.Colorable 4 := by
    simpa only [FlexibleWheelAdmitted.native_primal] using colour
  let e : Color ≃ Fin 4 := Fintype.equivFinOfCardEq (by decide : Fintype.card Color = 4)
  exact from_child (FlexibleWheelAdmitted.graph.recolorOfEmbedding e.symm.toEmbedding old.some)

end
end FourColor.FiveEarFlexibleContinuation
