import MettapediaFourColor.SparseOddWheelControl
import MettapediaFourColor.NativeTwoSeamContinuation

/-!
# The sparse control's joint wheel returns to admitted strict induction

An actual twenty-three-vertex triangular sphere is the normalized joint
quotient after removing its degree-two fringe. Its geometric frame and
strict dart count are checked independently of colouring. One complete
smaller colouring gives a complete literal quotient field, including the
removed two-star, and the uniform coupled-boundary law reconstructs the
forty-two-vertex control. No colouring table or classical certificate is
used. The strict induction hypothesis remains explicit.
-/
namespace FourColor.SparseOddWheelAdmitted
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness EulerianSphere ExceptionalOverlap

noncomputable section
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

abbrev V := Fin 23

def encodedRow (v : V) : ByteArray :=
  match v.val with
  | 0 => ByteArray.mk #[7, 9, 10]
  | 1 => ByteArray.mk #[7, 11, 12]
  | 2 => ByteArray.mk #[7, 13, 14]
  | 3 => ByteArray.mk #[7, 16, 20, 9, 8]
  | 4 => ByteArray.mk #[10, 20, 17, 21, 11]
  | 5 => ByteArray.mk #[12, 21, 18, 22, 13]
  | 6 => ByteArray.mk #[7, 15, 14, 22, 19]
  | 7 => ByteArray.mk #[6, 19, 18, 17, 16, 3, 8, 9, 0, 10, 11, 1, 12, 13, 2, 14, 15]
  | 8 => ByteArray.mk #[7, 3, 9]
  | 9 => ByteArray.mk #[7, 8, 3, 20, 10, 0]
  | 10 => ByteArray.mk #[0, 9, 20, 4, 11, 7]
  | 11 => ByteArray.mk #[7, 10, 4, 21, 12, 1]
  | 12 => ByteArray.mk #[5, 13, 7, 1, 11, 21]
  | 13 => ByteArray.mk #[5, 22, 14, 2, 7, 12]
  | 14 => ByteArray.mk #[6, 15, 7, 2, 13, 22]
  | 15 => ByteArray.mk #[6, 7, 14]
  | 16 => ByteArray.mk #[17, 20, 3, 7]
  | 17 => ByteArray.mk #[16, 7, 18, 21, 4, 20]
  | 18 => ByteArray.mk #[5, 21, 17, 7, 19, 22]
  | 19 => ByteArray.mk #[6, 22, 18, 7]
  | 20 => ByteArray.mk #[9, 3, 16, 17, 4, 10]
  | 21 => ByteArray.mk #[5, 12, 11, 4, 17, 18]
  | 22 => ByteArray.mk #[5, 18, 19, 6, 14, 13]
  | _ => ByteArray.empty

def star (v : V) : List V :=
  (encodedRow v).data.toList.map fun b => ⟨b.toNat % 23, by omega⟩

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

def parent : V → V := ![0, 7, 7, 7, 10, 18, 7, 0, 7, 0, 0, 7, 7, 7, 7, 7, 7, 7, 7, 7, 9, 18, 6]
def rank : V → ℕ := ![0, 2, 2, 2, 2, 3, 2, 1, 2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3]

theorem descending : ∀ v : V, v ≠ 0 → parent v ∈ star v ∧ rank (parent v) < rank v :=
  by decide +kernel

theorem connected : graph.Connected :=
  FiniteStarRotation.connected star symmetric loopless 0 parent rank descending

theorem degree_length (v : V) : graph.degree v = (star v).length :=
  FiniteStarRotation.degree_eq_length star symmetric loopless nodup v

theorem darts : Fintype.card graph.Dart = 126 := by
  calc
    _ = ∑ v : V, graph.degree v := graph.dart_card_eq_sum_degrees
    _ = ∑ v : V, (star v).length := Finset.sum_congr rfl (fun v _ => degree_length v)
    _ = _ := by decide +kernel

theorem sphere : SphericalSixStarSupply.Sphere graph rotation :=
  TriangularRotationSphere.of_dart_count rotation triangular connected cyclic
    (by change Fintype.card graph.Dart + 12 = 6 * Fintype.card V; rw [darts]; decide)

def core : V := 7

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

theorem odd_budget : (NativeCoreParity.oddOutside rotation.toRotationSystem core).card ≤ 12 := by
  simp only [NativeCoreParity.oddOutside, native_degree, degree_length]
  decide +kernel

theorem low : ∃ v, graph.Adj core v ∧ graph.degree v ≤ 4 := by
  simp_rw [degree_length]
  decide +kernel

def projection : SparseOddWheelControl.V → V := ![
  7, 7, 0, 1, 2, 7, 7, 7, 3, 4, 5, 6, 7, 7,
  7, 7, 7, 7, 7, 7, 8, 7, 7, 9, 10, 7, 7, 11,
  12, 7, 7, 13, 14, 7, 15, 16, 17, 18, 19, 20, 21, 22]

def coordinates : V → SparseOddWheelControl.V := ![
  2,3,4,8,9,10,11,18,20,23,24,27,28,31,32,34,35,36,37,38,39,40,41]

theorem coordinates_exact : ∀ v, projection (coordinates v) = v ∧ coordinates v ≠ 26 :=
  by decide +kernel

theorem projected_edges : ∀ u v : SparseOddWheelControl.V,
    SparseOddWheelControl.graph.Adj u v → u ≠ 26 → v ≠ 26 →
      graph.Adj (projection u) (projection v) ∨
        u ∈ SparseOddWheelControl.cluster ∧ v ∈ SparseOddWheelControl.cluster :=
  by decide +kernel

theorem removed_neighbours : ∀ v : SparseOddWheelControl.V,
    SparseOddWheelControl.graph.Adj 26 v →
      v ∈ SparseOddWheelControl.cluster ∨ projection v = 1 := by decide +kernel

theorem cluster_projection : ∀ v ∈ SparseOddWheelControl.cluster,
    v ≠ (26 : SparseOddWheelControl.V) ∧ projection v = core := by decide +kernel

def coreLift : V → SparseOddWheelControl.V := ![
  17,21,25,15,18,18,16,0,1,17,21,21,25,25,29,5,7,7,7,7,18,18,18]

def lift (a b : V) : SparseOddWheelControl.V :=
  if a = core then coreLift b else coordinates a

theorem lifted_edges : ∀ a b : V, graph.Adj a b →
    SparseOddWheelControl.graph.Adj (lift a b) (lift b a) ∧
      lift a b ≠ 26 ∧ lift b a ≠ 26 ∧ projection (lift a b) = a ∧
        projection (lift b a) = b := by decide +kernel

theorem edges_exact : ∀ a b : V, graph.Adj a b ↔ a ≠ b ∧
    ∃ u v : SparseOddWheelControl.V, SparseOddWheelControl.graph.Adj u v ∧
      u ≠ 26 ∧ v ≠ 26 ∧ projection u = a ∧ projection v = b := by
  intro a b
  constructor
  · intro edge
    have facts := lifted_edges a b edge
    exact ⟨edge.ne, lift a b, lift b a, facts⟩
  · rintro ⟨different, u, v, edge, first, second, left, right⟩
    rcases projected_edges u v edge first second with kept | ⟨hu,hv⟩
    · simpa only [left,right] using kept
    · exact (different (left.symm.trans ((cluster_projection u hu).2.trans
        ((cluster_projection v hv).2.symm.trans right)))).elim

def dartProjection (d : graph.Dart) : SparseOddWheelControl.graph.Dart :=
  ⟨(lift d.fst d.snd, lift d.snd d.fst), (lifted_edges d.fst d.snd d.adj).1⟩

theorem dart_projection_labels (d : graph.Dart) :
    projection (dartProjection d).fst = d.fst ∧
      projection (dartProjection d).snd = d.snd :=
  (lifted_edges d.fst d.snd d.adj).2.2.2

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

private theorem fourth : ∀ a b c : Color, ∃ d : Color, d ≠ a ∧ d ≠ b ∧ d ≠ c :=
  by decide +kernel

theorem reconstruct (C : graph.Coloring Color) : SparseOddWheelControl.graph.Colorable 4 := by
  classical
  obtain ⟨spare, hub, other, _⟩ := fourth (C core) (C 1) (C core)
  let value : SparseOddWheelControl.V → Color :=
    fun v => if v = 26 then spare else C (projection v)
  have constant (v) (inside : v ∈ SparseOddWheelControl.cluster) : value v = C core := by
    have facts := cluster_projection v inside
    simp only [value, ite_eq_right facts.1, facts.2]
  have edges (u v) (edge : SparseOddWheelControl.graph.Adj u v) :
      value u ≠ value v ∨ u ∈ SparseOddWheelControl.cluster ∧
        v ∈ SparseOddWheelControl.cluster := by
    by_cases hu : u = 26
    · subst u
      have hv : v ≠ 26 := edge.ne.symm
      apply Or.inl
      rcases removed_neighbours v edge with inside | same
      · simp only [value, ite_eq_left rfl, ite_eq_right hv, (cluster_projection v inside).2]
        exact hub
      · simp only [value, ite_eq_left rfl, ite_eq_right hv, same]
        exact other
    · by_cases hv : v = 26
      · subst v
        apply Or.inl
        rcases removed_neighbours u edge.symm with inside | same
        · simp only [value, ite_eq_right hu, ite_eq_left rfl, (cluster_projection u inside).2]
          exact hub.symm
        · simp only [value, ite_eq_right hu, ite_eq_left rfl, same]
          exact other.symm
      · rcases projected_edges u v edge hu hv with projected | inside
        · exact Or.inl (by
            simpa only [value, ite_eq_right hu, ite_eq_right hv] using C.valid projected)
        · exact Or.inr inside
  let quotientColour := SingleClusterQuotient.colouringOfField SparseOddWheelControl.cluster
    SparseOddWheelControl.graph (C core) value constant edges
  obtain ⟨whole, _⟩ := SparseOddWheelControl.reconstruct quotientColour
  let e : Color ≃ Fin 4 := Fintype.equivFinOfCardEq (by decide : Fintype.card Color = 4)
  exact ⟨SparseOddWheelControl.graph.recolorOfEmbedding e.toEmbedding whole⟩

theorem strict_darts : Nat.card rotation.toRotationSystem.D <
    Nat.card SparseOddWheelControl.rotation.toRotationSystem.D := by
  change Nat.card graph.Dart < Nat.card SparseOddWheelControl.graph.Dart
  simp only [Nat.card_eq_fintype_card, darts, SparseOddWheelControl.darts]
  decide

theorem operation : Function.Injective dartProjection ∧
    (∀ d : graph.Dart, dartProjection d.symm = (dartProjection d).symm) ∧
    Nat.card rotation.toRotationSystem.D <
      Nat.card SparseOddWheelControl.rotation.toRotationSystem.D ∧
    ∀ _colour : graph.Coloring Color, SparseOddWheelControl.graph.Colorable 4 :=
  ⟨dart_projection_injective, dart_projection_edge, strict_darts, reconstruct⟩

theorem supplied
    (smaller : NativeTwoSeamContinuation.Smaller SparseOddWheelControl.rotation.toRotationSystem) :
    SparseOddWheelControl.graph.Colorable 4 := by
  have colour := smaller rotation.toRotationSystem core (EulerianSphere.ofSimple rotation sphere)
    (by simpa only [native_degree] using minimum)
    (by simpa only [native_degree] using upper)
    (by simpa only [native_primal, native_degree] using remote)
    odd_budget (by simpa only [native_primal, native_degree]
      using low) operation.2.2.1
  have old : graph.Colorable 4 := by simpa only [native_primal] using colour
  let e : Color ≃ Fin 4 := Fintype.equivFinOfCardEq (by decide : Fintype.card Color = 4)
  exact reconstruct (graph.recolorOfEmbedding e.symm.toEmbedding old.some)

end
end FourColor.SparseOddWheelAdmitted
