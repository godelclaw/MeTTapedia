import MettapediaFourColor.FiniteStarRotation
import MettapediaFourColor.FlexibleWheelControl
import MettapediaFourColor.NativeTwoSeamContinuation

/-!
# The flexible wheel supplies an actual strict twenty-two-vertex child

The literal data specifies complete cyclic stars, not colourings. The
rotation, triangular faces and spherical Euler identity are checked
independently of the colouring reconstruction.
-/
namespace FourColor.FlexibleWheelAdmitted
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness EulerianSphere ExceptionalOverlap

noncomputable section
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

abbrev V := Fin 22

def encodedRow (v : V) : ByteArray :=
  match v.val with
  | 0 => ByteArray.mk #[7, 17, 16, 11, 21, 15, 10, 20, 14, 9, 13, 19, 8, 12, 18]
  | 1 => ByteArray.mk #[2, 3, 4, 5, 6]
  | 2 => ByteArray.mk #[1, 6, 16, 7, 12, 3]
  | 3 => ByteArray.mk #[1, 2, 12, 8, 13, 4]
  | 4 => ByteArray.mk #[1, 3, 13, 9, 14, 5]
  | 5 => ByteArray.mk #[1, 4, 14, 10, 15, 6]
  | 6 => ByteArray.mk #[1, 5, 15, 11, 16, 2]
  | 7 => ByteArray.mk #[0, 18, 12, 2, 16, 17]
  | 8 => ByteArray.mk #[0, 19, 13, 3, 12]
  | 9 => ByteArray.mk #[0, 14, 4, 13]
  | 10 => ByteArray.mk #[0, 15, 5, 14, 20]
  | 11 => ByteArray.mk #[0, 16, 6, 15, 21]
  | 12 => ByteArray.mk #[0, 8, 3, 2, 7, 18]
  | 13 => ByteArray.mk #[0, 9, 4, 3, 8, 19]
  | 14 => ByteArray.mk #[0, 20, 10, 5, 4, 9]
  | 15 => ByteArray.mk #[0, 21, 11, 6, 5, 10]
  | 16 => ByteArray.mk #[0, 17, 7, 2, 6, 11]
  | 17 => ByteArray.mk #[0, 7, 16]
  | 18 => ByteArray.mk #[0, 12, 7]
  | 19 => ByteArray.mk #[0, 13, 8]
  | 20 => ByteArray.mk #[0, 10, 14]
  | 21 => ByteArray.mk #[0, 11, 15]
  | _ => ByteArray.empty

def star (v : V) : List V :=
  (encodedRow v).data.toList.map fun b => ⟨b.toNat % 22, by omega⟩

theorem symmetric : ∀ u v : V, v ∈ star u → u ∈ star v := by decide +kernel
theorem loopless : ∀ v : V, v ∉ star v := by decide +kernel
theorem nodup : ∀ v : V, (star v).Nodup := by decide +kernel

def graph := FiniteStarRotation.graph star symmetric loopless
instance : DecidableRel graph.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∈ star _))
instance : graph.LocallyFinite := fun v => Subtype.fintype (fun w => graph.Adj v w)

theorem steps : FiniteStarRotation.Steps star := by
  unfold FiniteStarRotation.Steps
  decide +kernel

def outer : graph.Dart := ⟨(0,7), by decide +kernel⟩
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

def parent : V → V := ![0,2,7,13,14,15,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def rank : V → ℕ := ![0,3,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]

theorem descending : ∀ v : V, v ≠ 0 → parent v ∈ star v ∧ rank (parent v) < rank v :=
  by decide +kernel

theorem connected : graph.Connected :=
  FiniteStarRotation.connected star symmetric loopless 0 parent rank descending

theorem degree_length (v : V) : graph.degree v = (star v).length :=
  FiniteStarRotation.degree_eq_length star symmetric loopless nodup v

theorem darts : Fintype.card graph.Dart = 120 := by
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

theorem odd_exact : (NativeCoreParity.oddOutside rotation.toRotationSystem core).card = 9 := by
  simp only [NativeCoreParity.oddOutside, native_degree, degree_length]
  decide +kernel

theorem odd_budget : (NativeCoreParity.oddOutside rotation.toRotationSystem core).card ≤ 12 :=
  by rw [odd_exact]; decide

theorem low : ∃ v, graph.Adj core v ∧ graph.degree v ≤ 4 := by
  simp_rw [degree_length]
  decide +kernel

def projection : FlexibleWheelControl.V → V := ![
  0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13,
  14, 15, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  17, 0, 18, 0, 19, 0, 0, 0, 20, 0, 21, 0]

def coordinates : V → FlexibleWheelControl.V := ![
  0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13,
  14, 15, 16, 28, 30, 32, 36, 38]

theorem coordinates_exact : ∀ v, projection (coordinates v) = v := by decide +kernel

theorem projected_edges : ∀ u v : FlexibleWheelControl.V,
    FlexibleWheelControl.graph.Adj u v →
      graph.Adj (projection u) (projection v) ∨
        u ∈ FlexibleWheelControl.cluster ∧ v ∈ FlexibleWheelControl.cluster :=
  by decide +kernel

theorem cluster_projection : ∀ v ∈ FlexibleWheelControl.cluster,
    projection v = core := by decide +kernel

def coreLift : V → FlexibleWheelControl.V := ![
  0, 0, 0, 0, 0, 0, 0, 29, 31, 33, 37, 39, 31, 33,
  35, 37, 39, 17, 18, 20, 24, 26]

def lift (a b : V) : FlexibleWheelControl.V :=
  if a = core then coreLift b else coordinates a

theorem lifted_edges : ∀ a b : V, graph.Adj a b →
    FlexibleWheelControl.graph.Adj (lift a b) (lift b a) ∧
      projection (lift a b) = a ∧ projection (lift b a) = b := by decide +kernel

theorem edges_exact : ∀ a b : V, graph.Adj a b ↔ a ≠ b ∧
    ∃ u v : FlexibleWheelControl.V, FlexibleWheelControl.graph.Adj u v ∧
      projection u = a ∧ projection v = b := by
  intro a b
  constructor
  · intro edge
    exact ⟨edge.ne,lift a b,lift b a,lifted_edges a b edge⟩
  · rintro ⟨different,u,v,edge,left,right⟩
    rcases projected_edges u v edge with kept | ⟨hu,hv⟩
    · simpa only [left,right] using kept
    · exact (different (left.symm.trans ((cluster_projection u hu).trans
        ((cluster_projection v hv).symm.trans right)))).elim

def dartProjection (d : graph.Dart) : FlexibleWheelControl.graph.Dart :=
  ⟨(lift d.fst d.snd, lift d.snd d.fst), (lifted_edges d.fst d.snd d.adj).1⟩

theorem dart_projection_labels (d : graph.Dart) :
    projection (dartProjection d).fst = d.fst ∧
      projection (dartProjection d).snd = d.snd :=
  (lifted_edges d.fst d.snd d.adj).2

theorem dart_projection_injective : Function.Injective dartProjection := by
  intro a b same
  apply SimpleGraph.Dart.ext
  exact Prod.ext
    ((dart_projection_labels a).1.symm.trans
      ((congrArg (fun d => projection d.fst) same).trans (dart_projection_labels b).1))
    ((dart_projection_labels a).2.symm.trans
      ((congrArg (fun d => projection d.snd) same).trans (dart_projection_labels b).2))

theorem dart_projection_edge (d : graph.Dart) :
    dartProjection d.symm = (dartProjection d).symm := by
  apply SimpleGraph.Dart.ext
  rfl

theorem reconstruct (C : graph.Coloring Color) : FlexibleWheelControl.graph.Colorable 4 := by
  classical
  let value : FlexibleWheelControl.V → Color := fun v => C (projection v)
  have constant (v) (inside : v ∈ FlexibleWheelControl.cluster) : value v = C core := by
    exact congrArg C (cluster_projection v inside)
  have edges (u v) (edge : FlexibleWheelControl.graph.Adj u v) :
      value u ≠ value v ∨ u ∈ FlexibleWheelControl.cluster ∧
        v ∈ FlexibleWheelControl.cluster := by
    rcases projected_edges u v edge with kept | inside
    · exact Or.inl (C.valid kept)
    · exact Or.inr inside
  let quotientColour := SingleClusterQuotient.colouringOfField FlexibleWheelControl.cluster
    FlexibleWheelControl.graph (C core) value constant edges
  obtain ⟨whole,_⟩ := FlexibleWheelControl.reconstruct quotientColour
  let e : Color ≃ Fin 4 := Fintype.equivFinOfCardEq (by decide : Fintype.card Color = 4)
  exact ⟨FlexibleWheelControl.graph.recolorOfEmbedding e.toEmbedding whole⟩

theorem strict_darts : Nat.card rotation.toRotationSystem.D <
    Nat.card FlexibleWheelControl.rotation.toRotationSystem.D := by
  change Nat.card graph.Dart < Nat.card FlexibleWheelControl.graph.Dart
  simp only [Nat.card_eq_fintype_card, darts, FlexibleWheelControl.darts]
  decide

theorem operation : Function.Injective dartProjection ∧
    (∀ d : graph.Dart, dartProjection d.symm = (dartProjection d).symm) ∧
    Nat.card rotation.toRotationSystem.D <
      Nat.card FlexibleWheelControl.rotation.toRotationSystem.D ∧
    ∀ _colour : graph.Coloring Color, FlexibleWheelControl.graph.Colorable 4 :=
  ⟨dart_projection_injective,dart_projection_edge,strict_darts,reconstruct⟩

theorem supplied
    (smaller : NativeTwoSeamContinuation.Smaller FlexibleWheelControl.rotation.toRotationSystem) :
    FlexibleWheelControl.graph.Colorable 4 := by
  have colour := smaller rotation.toRotationSystem core (EulerianSphere.ofSimple rotation sphere)
    (by simpa only [native_degree] using minimum)
    (by simpa only [native_degree] using upper)
    (by simpa only [native_primal,native_degree] using remote)
    odd_budget (by simpa only [native_primal,native_degree] using low) operation.2.2.1
  have old : graph.Colorable 4 := by simpa only [native_primal] using colour
  let e : Color ≃ Fin 4 := Fintype.equivFinOfCardEq (by decide : Fintype.card Color = 4)
  exact reconstruct (graph.recolorOfEmbedding e.symm.toEmbedding old.some)

end
end FourColor.FlexibleWheelAdmitted
