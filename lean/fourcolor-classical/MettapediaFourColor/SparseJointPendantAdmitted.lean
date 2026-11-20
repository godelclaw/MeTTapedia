import MettapediaFourColor.SparseJointPendantControl
import MettapediaFourColor.NativeTwoSeamContinuation

/-!
# The joint pendant control returns to admitted strict induction

The literal joint quotient has thirteen odd noncore vertices. Removing
its actual three-valent vertex with two five-valent noncore neighbours
returns ten odd vertices. The independently constructed target is a
strictly smaller spherical map in the existing native domain. One complete
target colouring restores the deleted vertex and then all pendant paths
and the cycle jointly. Actual source darts witness the retained edges.
The strict recursive hypothesis and universal supply remain separate.
-/
namespace FourColor.SparseJointPendantAdmitted
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness EulerianSphere ExceptionalOverlap

noncomputable section
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

abbrev V := Fin 22

def encodedRow (v : V) : ByteArray :=
  match v.val with
  | 0 => ByteArray.mk #[5,8,6,7]
  | 1 => ByteArray.mk #[6,18,17,16,15,7]
  | 2 => ByteArray.mk #[10,19,16,20,11]
  | 3 => ByteArray.mk #[12,20,17,21,13]
  | 4 => ByteArray.mk #[8,14,21,18]
  | 5 => ByteArray.mk #[0,7,8]
  | 6 => ByteArray.mk #[0,8,18,1,7]
  | 7 => ByteArray.mk #[0,6,1,15,8,5]
  | 8 => ByteArray.mk #[0,5,7,15,19,9,10,11,12,13,14,4,18,6]
  | 9 => ByteArray.mk #[8,19,10]
  | 10 => ByteArray.mk #[2,11,8,9,19]
  | 11 => ByteArray.mk #[2,20,12,8,10]
  | 12 => ByteArray.mk #[3,13,8,11,20]
  | 13 => ByteArray.mk #[3,21,14,8,12]
  | 14 => ByteArray.mk #[4,8,13,21]
  | 15 => ByteArray.mk #[1,16,19,8,7]
  | 16 => ByteArray.mk #[1,17,20,2,19,15]
  | 17 => ByteArray.mk #[1,18,21,3,20,16]
  | 18 => ByteArray.mk #[1,6,8,4,21,17]
  | 19 => ByteArray.mk #[2,10,9,8,15,16]
  | 20 => ByteArray.mk #[2,16,17,3,12,11]
  | 21 => ByteArray.mk #[3,17,18,4,14,13]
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

def parent : V → V := ![0,6,19,12,8,0,0,0,0,8,8,8,8,8,8,8,15,18,8,8,11,13]
def rank : V → ℕ := ![0,2,3,3,2,1,1,1,1,2,2,2,2,2,2,2,3,3,2,2,3,3]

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

def core : V := 8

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

theorem odd_exact : (NativeCoreParity.oddOutside rotation.toRotationSystem core).card = 10 := by
  simp only [NativeCoreParity.oddOutside, native_degree, degree_length]
  decide +kernel

theorem odd_budget : (NativeCoreParity.oddOutside rotation.toRotationSystem core).card ≤ 12 := by
  rw [odd_exact]
  decide

theorem low : ∃ v, graph.Adj core v ∧ graph.degree v ≤ 4 := by
  simp_rw [degree_length]
  decide +kernel

def projection : SparseJointPendantControl.V → V := ![
  0,8,8,8,8,8,8,1,8,2,3,4,5,8,
  6,7,8,8,8,8,8,8,8,9,10,8,8,11,
  12,8,8,13,14,8,8,15,16,17,18,19,20,21]

def coordinates : V → SparseJointPendantControl.V := ![
  0,7,9,10,11,12,14,15,18,23,24,27,28,31,
  32,35,36,37,38,39,40,41]

theorem coordinates_exact : ∀ v, projection (coordinates v) = v ∧ coordinates v ≠ 34 :=
  by decide +kernel

theorem projected_edges : ∀ u v : SparseJointPendantControl.V,
    SparseJointPendantControl.graph.Adj u v → u ≠ 34 → v ≠ 34 →
      graph.Adj (projection u) (projection v) ∨
        u ∈ SparseJointPendantControl.cluster ∧ v ∈ SparseJointPendantControl.cluster :=
  by decide +kernel

theorem removed_neighbours : ∀ v : SparseJointPendantControl.V,
    SparseJointPendantControl.graph.Adj 34 v →
      v ∈ SparseJointPendantControl.cluster ∨ projection v = 4 ∨ projection v = 14 :=
  by decide +kernel

theorem cluster_projection : ∀ v ∈ SparseJointPendantControl.cluster,
    v ≠ (34 : SparseJointPendantControl.V) ∧ projection v = core := by decide +kernel

def coreLift : V → SparseJointPendantControl.V := ![
  13,18,18,18,16,1,16,8,18,2,2,3,3,4,
  4,8,18,18,16,8,18,18]

def lift (a b : V) : SparseJointPendantControl.V :=
  if a = core then coreLift b else coordinates a

theorem lifted_edges : ∀ a b : V, graph.Adj a b →
    SparseJointPendantControl.graph.Adj (lift a b) (lift b a) ∧
      lift a b ≠ 34 ∧ lift b a ≠ 34 ∧ projection (lift a b) = a ∧
        projection (lift b a) = b := by decide +kernel

theorem edges_exact : ∀ a b : V, graph.Adj a b ↔ a ≠ b ∧
    ∃ u v : SparseJointPendantControl.V, SparseJointPendantControl.graph.Adj u v ∧
      u ≠ 34 ∧ v ≠ 34 ∧ projection u = a ∧ projection v = b := by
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

def dartProjection (d : graph.Dart) : SparseJointPendantControl.graph.Dart :=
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

theorem reconstruct (C : graph.Coloring Color) : SparseJointPendantControl.graph.Colorable 4 := by
  classical
  obtain ⟨spare,hub,first,last⟩ := fourth (C core) (C 4) (C 14)
  let value : SparseJointPendantControl.V → Color :=
    fun v => if v = 34 then spare else C (projection v)
  have constant (v) (inside : v ∈ SparseJointPendantControl.cluster) : value v = C core := by
    have facts := cluster_projection v inside
    simp only [value,ite_eq_right facts.1,facts.2]
  have edges (u v) (edge : SparseJointPendantControl.graph.Adj u v) :
      value u ≠ value v ∨ u ∈ SparseJointPendantControl.cluster ∧
        v ∈ SparseJointPendantControl.cluster := by
    by_cases hu : u = 34
    · subst u
      have hv : v ≠ 34 := edge.ne.symm
      apply Or.inl
      rcases removed_neighbours v edge with inside | same | same
      · simp only [value,ite_eq_left rfl,ite_eq_right hv,(cluster_projection v inside).2]
        exact hub
      · simp only [value,ite_eq_left rfl,ite_eq_right hv,same]
        exact first
      · simp only [value,ite_eq_left rfl,ite_eq_right hv,same]
        exact last
    · by_cases hv : v = 34
      · subst v
        apply Or.inl
        rcases removed_neighbours u edge.symm with inside | same | same
        · simp only [value,ite_eq_right hu,ite_eq_left rfl,(cluster_projection u inside).2]
          exact hub.symm
        · simp only [value,ite_eq_right hu,ite_eq_left rfl,same]
          exact first.symm
        · simp only [value,ite_eq_right hu,ite_eq_left rfl,same]
          exact last.symm
      · rcases projected_edges u v edge hu hv with kept | inside
        · exact Or.inl (by simpa only [value,ite_eq_right hu,ite_eq_right hv] using C.valid kept)
        · exact Or.inr inside
  let quotientColour := SingleClusterQuotient.colouringOfField SparseJointPendantControl.cluster
    SparseJointPendantControl.graph (C core) value constant edges
  obtain ⟨whole,_⟩ := SparseJointPendantControl.reconstruct quotientColour
  let e : Color ≃ Fin 4 := Fintype.equivFinOfCardEq (by decide : Fintype.card Color = 4)
  exact ⟨SparseJointPendantControl.graph.recolorOfEmbedding e.toEmbedding whole⟩

theorem strict_darts : Nat.card rotation.toRotationSystem.D <
    Nat.card SparseJointPendantControl.rotation.toRotationSystem.D := by
  change Nat.card graph.Dart < Nat.card SparseJointPendantControl.graph.Dart
  simp only [Nat.card_eq_fintype_card, darts, SparseDegreeListObstruction.Post.darts]
  decide

theorem operation : Function.Injective dartProjection ∧
    (∀ d : graph.Dart, dartProjection d.symm = (dartProjection d).symm) ∧
    Nat.card rotation.toRotationSystem.D <
      Nat.card SparseJointPendantControl.rotation.toRotationSystem.D ∧
    ∀ _colour : graph.Coloring Color, SparseJointPendantControl.graph.Colorable 4 :=
  ⟨dart_projection_injective, dart_projection_edge, strict_darts, reconstruct⟩

theorem supplied
    (smaller : NativeTwoSeamContinuation.Smaller
      SparseJointPendantControl.rotation.toRotationSystem) :
    SparseJointPendantControl.graph.Colorable 4 := by
  have colour := smaller rotation.toRotationSystem core (EulerianSphere.ofSimple rotation sphere)
    (by simpa only [native_degree] using minimum)
    (by simpa only [native_degree] using upper)
    (by simpa only [native_primal, native_degree] using remote)
    odd_budget (by simpa only [native_primal, native_degree]
      using low) operation.2.2.1
  have old : graph.Colorable 4 := by simpa only [native_primal] using colour
  let e : Color ≃ Fin 4 := Fintype.equivFinOfCardEq (by decide : Fintype.card Color = 4)
  exact reconstruct (graph.recolorOfEmbedding e.symm.toEmbedding old.some)

theorem parent_supplied
    (smaller : NativeTwoSeamContinuation.Smaller SparseDegreeListNativeControl.R) :
    SparseDegreeListObstruction.Parent.graph.Colorable 4 := by
  have control_strict : Nat.card SparseJointPendantControl.rotation.toRotationSystem.D <
      Nat.card SparseDegreeListNativeControl.R.D := by
    change Nat.card SparseDegreeListObstruction.Post.graph.Dart <
      Nat.card SparseDegreeListObstruction.Parent.graph.Dart
    simp only [Nat.card_eq_fintype_card,SparseDegreeListObstruction.Post.darts,
      SparseDegreeListObstruction.Parent.darts]
    decide
  have inner : NativeTwoSeamContinuation.Smaller
      SparseJointPendantControl.rotation.toRotationSystem := by
    intro W F vertices vertexEq edges edgeEq S marker geometry minimum upper remote odd low size
    exact smaller S marker geometry minimum upper remote odd low (size.trans control_strict)
  exact SparseDegreeListNativeControl.reconstruct (supplied inner).some

def parentDartProjection (d : graph.Dart) : SparseDegreeListObstruction.Parent.graph.Dart :=
  ⟨(SparseDegreeListObstruction.Parent.retained (dartProjection d).fst,
    SparseDegreeListObstruction.Parent.retained (dartProjection d).snd),
    (SparseDegreeListObstruction.Parent.retained_edges _ _).mp (dartProjection d).adj⟩

theorem parent_dart_injective : Function.Injective parentDartProjection := by
  intro a b same
  apply dart_projection_injective
  apply SimpleGraph.Dart.ext
  apply Prod.ext
  · apply Fin.ext
    exact congrArg (fun d : SparseDegreeListObstruction.Parent.graph.Dart => d.fst.val) same
  · apply Fin.ext
    exact congrArg (fun d : SparseDegreeListObstruction.Parent.graph.Dart => d.snd.val) same

theorem parent_dart_edge (d : graph.Dart) :
    parentDartProjection d.symm = (parentDartProjection d).symm := by
  apply SimpleGraph.Dart.ext
  rfl

theorem parent_strict : Nat.card rotation.toRotationSystem.D <
    Nat.card SparseDegreeListNativeControl.R.D := by
  change Nat.card graph.Dart < Nat.card SparseDegreeListObstruction.Parent.graph.Dart
  simp only [Nat.card_eq_fintype_card,darts,SparseDegreeListObstruction.Parent.darts]
  decide

theorem parent_operation : Function.Injective parentDartProjection ∧
    (∀ d : graph.Dart, parentDartProjection d.symm = (parentDartProjection d).symm) ∧
    Nat.card rotation.toRotationSystem.D < Nat.card SparseDegreeListNativeControl.R.D ∧
    ∀ _colour : graph.Coloring Color, SparseDegreeListObstruction.Parent.graph.Colorable 4 :=
  ⟨parent_dart_injective,parent_dart_edge,parent_strict,
    fun colour => SparseDegreeListNativeControl.reconstruct (reconstruct colour).some⟩

end
end FourColor.SparseJointPendantAdmitted
