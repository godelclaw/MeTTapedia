import MettapediaFourColor.SharedPortTreeCollision
import MettapediaFourColor.NativeTwoSeamContinuation

/-!
# The branching tree returns to actual admitted induction

The raw quotient has one actual degree-two vertex. Suppressing it gives an
independently constructed twenty-vertex spherical target with ten odd
noncore vertices. A complete target colouring restores that vertex, supplies
one whole quotient field and reconstructs the active tree. Every target
edge has actual source ancestry. Universal supply remains separate.
-/
namespace FourColor.SharedPortTreeAdmitted
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness EulerianSphere ExceptionalOverlap

noncomputable section
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

abbrev V := Fin 20

def encodedRow (v : V) : ByteArray :=
  match v.val with
  | 0 => ByteArray.mk #[10,11,9,6,7]
  | 1 => ByteArray.mk #[9,13,6,12]
  | 2 => ByteArray.mk #[6,17,16,15,14]
  | 3 => ByteArray.mk #[6,14,18]
  | 4 => ByteArray.mk #[19,10,8,6,16]
  | 5 => ByteArray.mk #[17,6,13,11,19]
  | 6 => ByteArray.mk #[2,14,3,18,15,16,4,8,7,0,9,12,1,13,5,17]
  | 7 => ByteArray.mk #[8,10,0,6]
  | 8 => ByteArray.mk #[10,7,6,4]
  | 9 => ByteArray.mk #[11,13,1,12,6,0]
  | 10 => ByteArray.mk #[8,4,19,11,0,7]
  | 11 => ByteArray.mk #[0,10,19,5,13,9]
  | 12 => ByteArray.mk #[1,6,9]
  | 13 => ByteArray.mk #[9,11,5,6,1]
  | 14 => ByteArray.mk #[15,18,3,6,2]
  | 15 => ByteArray.mk #[14,2,16,6,18]
  | 16 => ByteArray.mk #[19,4,6,15,2,17]
  | 17 => ByteArray.mk #[6,5,19,16,2]
  | 18 => ByteArray.mk #[6,3,14,15]
  | 19 => ByteArray.mk #[11,10,4,16,17,5]
  | _ => ByteArray.empty

def star (v : V) : List V :=
  (encodedRow v).data.toList.map fun b => ⟨b.toNat % 20, by omega⟩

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

def parent : V → V := ![0,9,6,6,10,11,0,0,10,0,0,0,9,11,6,6,6,6,6,10]
def rank : V → ℕ := ![0,2,2,2,2,2,1,1,2,1,1,1,2,2,2,2,2,2,2,2]

theorem descending : ∀ v : V, v ≠ 0 → parent v ∈ star v ∧ rank (parent v) < rank v :=
  by decide +kernel

theorem connected : graph.Connected :=
  FiniteStarRotation.connected star symmetric loopless 0 parent rank descending

theorem degree_length (v : V) : graph.degree v = (star v).length :=
  FiniteStarRotation.degree_eq_length star symmetric loopless nodup v

theorem darts : Fintype.card graph.Dart = 108 := by
  calc
    _ = ∑ v : V, graph.degree v := graph.dart_card_eq_sum_degrees
    _ = ∑ v : V, (star v).length := Finset.sum_congr rfl (fun v _ => degree_length v)
    _ = _ := by decide +kernel

theorem sphere : SphericalSixStarSupply.Sphere graph rotation :=
  TriangularRotationSphere.of_dart_count rotation triangular connected cyclic
    (by change Fintype.card graph.Dart + 12 = 6 * Fintype.card V; rw [darts]; decide)

def core : V := 6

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

def projection : SharedPortTreeOccurrence.V → V := ![
  6,6,6,6,0,1,6,2,3,6,4,5,6,6,
  6,6,6,6,6,6,6,6,6,6,6,7,6,6,
  8,9,6,10,11,12,13,14,15,16,17,18,6,19]

def coordinates : V → SharedPortTreeOccurrence.V := ![
  4,5,7,8,10,11,18,25,28,29,31,32,33,34,
  35,36,37,38,39,41]

theorem coordinates_exact : ∀ v, projection (coordinates v) = v ∧ coordinates v ≠ 19 :=
  by decide +kernel

theorem projected_edges : ∀ u v : SharedPortTreeOccurrence.V,
    SharedPortTreeOccurrence.graph.Adj u v → u ≠ 19 → v ≠ 19 →
      graph.Adj (projection u) (projection v) ∨
        u ∈ SharedPortTreeOccurrence.cluster ∧ v ∈ SharedPortTreeOccurrence.cluster :=
  by decide +kernel

theorem removed_neighbours : ∀ v : SharedPortTreeOccurrence.V,
    SharedPortTreeOccurrence.graph.Adj 19 v →
      v ∈ SharedPortTreeOccurrence.cluster ∨ projection v = 12 :=
  by decide +kernel

theorem cluster_projection : ∀ v ∈ SharedPortTreeOccurrence.cluster,
    v ≠ (19 : SharedPortTreeOccurrence.V) ∧ projection v = core := by decide +kernel

def coreLift : V → SharedPortTreeOccurrence.V := ![
  30,13,14,12,40,16,0,3,3,30,18,18,6,13,
  15,9,40,14,9,18]

def lift (a b : V) : SharedPortTreeOccurrence.V :=
  if a = core then coreLift b else coordinates a

theorem lifted_edges : ∀ a b : V, graph.Adj a b →
    SharedPortTreeOccurrence.graph.Adj (lift a b) (lift b a) ∧
      lift a b ≠ 19 ∧ lift b a ≠ 19 ∧ projection (lift a b) = a ∧
        projection (lift b a) = b := by decide +kernel

theorem edges_exact : ∀ a b : V, graph.Adj a b ↔ a ≠ b ∧
    ∃ u v : SharedPortTreeOccurrence.V, SharedPortTreeOccurrence.graph.Adj u v ∧
      u ≠ 19 ∧ v ≠ 19 ∧ projection u = a ∧ projection v = b := by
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

def dartProjection (d : graph.Dart) : SharedPortTreeOccurrence.graph.Dart :=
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

theorem reconstruct (C : graph.Coloring Color) : SharedPortTreeOccurrence.graph.Colorable 4 := by
  classical
  obtain ⟨spare,hub,first,_⟩ := fourth (C core) (C 12) (C 12)
  let value : SharedPortTreeOccurrence.V → Color :=
    fun v => if v = 19 then spare else C (projection v)
  have constant (v) (inside : v ∈ SharedPortTreeOccurrence.cluster) : value v = C core := by
    have facts := cluster_projection v inside
    simp only [value,ite_eq_right facts.1,facts.2]
  have edges (u v) (edge : SharedPortTreeOccurrence.graph.Adj u v) :
      value u ≠ value v ∨ u ∈ SharedPortTreeOccurrence.cluster ∧
        v ∈ SharedPortTreeOccurrence.cluster := by
    by_cases hu : u = 19
    · subst u
      have hv : v ≠ 19 := edge.ne.symm
      apply Or.inl
      rcases removed_neighbours v edge with inside | same
      · simp only [value,ite_eq_left rfl,ite_eq_right hv,(cluster_projection v inside).2]
        exact hub
      · simp only [value,ite_eq_left rfl,ite_eq_right hv,same]
        exact first
    · by_cases hv : v = 19
      · subst v
        apply Or.inl
        rcases removed_neighbours u edge.symm with inside | same
        · simp only [value,ite_eq_right hu,ite_eq_left rfl,(cluster_projection u inside).2]
          exact hub.symm
        · simp only [value,ite_eq_right hu,ite_eq_left rfl,same]
          exact first.symm
      · rcases projected_edges u v edge hu hv with kept | inside
        · exact Or.inl (by simpa only [value,ite_eq_right hu,ite_eq_right hv] using C.valid kept)
        · exact Or.inr inside
  let quotientColour := SingleClusterQuotient.colouringOfField SharedPortTreeOccurrence.cluster
    SharedPortTreeOccurrence.graph (C core) value constant edges
  obtain ⟨whole,_⟩ := SharedPortTreeCollision.reconstruct quotientColour
  let e : Color ≃ Fin 4 := Fintype.equivFinOfCardEq (by decide : Fintype.card Color = 4)
  exact ⟨SharedPortTreeOccurrence.graph.recolorOfEmbedding e.toEmbedding whole⟩

theorem strict_darts : Nat.card rotation.toRotationSystem.D <
    Nat.card SharedPortTreeOccurrence.rotation.toRotationSystem.D := by
  change Nat.card graph.Dart < Nat.card SharedPortTreeOccurrence.graph.Dart
  simp only [Nat.card_eq_fintype_card, darts, SharedPortTreeGeometry.Post.darts]
  decide

theorem operation : Function.Injective dartProjection ∧
    (∀ d : graph.Dart, dartProjection d.symm = (dartProjection d).symm) ∧
    Nat.card rotation.toRotationSystem.D <
      Nat.card SharedPortTreeOccurrence.rotation.toRotationSystem.D ∧
    ∀ _colour : graph.Coloring Color, SharedPortTreeOccurrence.graph.Colorable 4 :=
  ⟨dart_projection_injective, dart_projection_edge, strict_darts, reconstruct⟩

theorem supplied
    (smaller : NativeTwoSeamContinuation.Smaller
      SharedPortTreeOccurrence.rotation.toRotationSystem) :
    SharedPortTreeOccurrence.graph.Colorable 4 := by
  have colour := smaller rotation.toRotationSystem core (EulerianSphere.ofSimple rotation sphere)
    (by simpa only [native_degree] using minimum)
    (by simpa only [native_degree] using upper)
    (by simpa only [native_primal, native_degree] using remote)
    odd_budget (by simpa only [native_primal, native_degree]
      using low) operation.2.2.1
  have old : graph.Colorable 4 := by simpa only [native_primal] using colour
  let e : Color ≃ Fin 4 := Fintype.equivFinOfCardEq (by decide : Fintype.card Color = 4)
  exact reconstruct (graph.recolorOfEmbedding e.symm.toEmbedding old.some)


abbrev ParentGraph := SharedPortTreeGeometry.Parent.graph
abbrev ParentR := SharedPortTreeGeometry.Parent.rotation.toRotationSystem

def truncate (v : SharedPortTreeGeometry.Parent.V) : SharedPortTreeOccurrence.V :=
  ⟨v.val % 42,Nat.mod_lt _ (by decide)⟩

theorem truncate_edges : ∀ u v : SharedPortTreeGeometry.Parent.V,
    ParentGraph.Adj u v → u ≠ 42 → v ≠ 42 →
      SharedPortTreeOccurrence.graph.Adj (truncate u) (truncate v) := by decide +kernel

theorem ear_neighbours : ∀ v : SharedPortTreeGeometry.Parent.V,
    ParentGraph.Adj 42 v → v = 5 ∨ v = 13 ∨ v = 18 := by decide +kernel

theorem parent_reconstruct (colour : SharedPortTreeOccurrence.graph.Colorable 4) :
    ParentGraph.Colorable 4 := by
  let e : Color ≃ Fin 4 := Fintype.equivFinOfCardEq (by decide : Fintype.card Color = 4)
  let C := SharedPortTreeOccurrence.graph.recolorOfEmbedding e.symm.toEmbedding colour.some
  obtain ⟨spare,h5,h13,h18⟩ := fourth (C 5) (C 13) (C 18)
  let field (v : SharedPortTreeGeometry.Parent.V) := if v = 42 then spare else C (truncate v)
  have proper (u v : SharedPortTreeGeometry.Parent.V) (edge : ParentGraph.Adj u v) :
      field u ≠ field v := by
    by_cases hu : u = 42
    · subst u
      have hv : v ≠ 42 := edge.ne.symm
      simp only [field,ite_eq_left rfl,ite_eq_right hv]
      rcases ear_neighbours v edge with rfl | rfl | rfl
      · exact h5
      · exact h13
      · exact h18
    · by_cases hv : v = 42
      · subst v
        simp only [field,ite_eq_right hu,ite_eq_left rfl]
        rcases ear_neighbours u edge.symm with rfl | rfl | rfl
        · exact h5.symm
        · exact h13.symm
        · exact h18.symm
      · simp only [field,ite_eq_right hu,ite_eq_right hv]
        exact C.valid (truncate_edges u v edge hu hv)
  let whole : ParentGraph.Coloring Color := .mk field (fun edge => proper _ _ edge)
  exact ⟨ParentGraph.recolorOfEmbedding e.toEmbedding whole⟩

def parentDartProjection (d : graph.Dart) : ParentGraph.Dart :=
  ⟨(SharedPortTreeGeometry.Parent.retained (dartProjection d).fst,
    SharedPortTreeGeometry.Parent.retained (dartProjection d).snd),
    (SharedPortTreeGeometry.Parent.retained_edges _ _).mp (dartProjection d).adj⟩

theorem parent_dart_injective : Function.Injective parentDartProjection := by
  intro a b same
  apply dart_projection_injective
  apply SimpleGraph.Dart.ext
  apply Prod.ext
  · apply Fin.ext
    exact congrArg (fun d : ParentGraph.Dart => d.fst.val) same
  · apply Fin.ext
    exact congrArg (fun d : ParentGraph.Dart => d.snd.val) same

theorem parent_dart_edge (d : graph.Dart) :
    parentDartProjection d.symm = (parentDartProjection d).symm := by
  apply SimpleGraph.Dart.ext
  rfl

theorem parent_strict : Nat.card rotation.toRotationSystem.D < Nat.card ParentR.D := by
  change Nat.card graph.Dart < Nat.card ParentGraph.Dart
  simp only [Nat.card_eq_fintype_card,darts,SharedPortTreeGeometry.Parent.darts]
  decide

theorem parent_operation : Function.Injective parentDartProjection ∧
    (∀ d : graph.Dart, parentDartProjection d.symm = (parentDartProjection d).symm) ∧
    Nat.card rotation.toRotationSystem.D < Nat.card ParentR.D ∧
    ∀ _colour : graph.Coloring Color, ParentGraph.Colorable 4 :=
  ⟨parent_dart_injective,parent_dart_edge,parent_strict,
    fun colour => parent_reconstruct (reconstruct colour)⟩

theorem parent_supplied (smaller : NativeTwoSeamContinuation.Smaller ParentR) :
    ParentGraph.Colorable 4 := by
  have colour := smaller rotation.toRotationSystem core (EulerianSphere.ofSimple rotation sphere)
    (by simpa only [native_degree] using minimum)
    (by simpa only [native_degree] using upper)
    (by simpa only [native_primal,native_degree] using remote) odd_budget
    (by simpa only [native_primal,native_degree] using low) parent_strict
  have small : graph.Colorable 4 := by simpa only [native_primal] using colour
  let e : Color ≃ Fin 4 := Fintype.equivFinOfCardEq (by decide : Fintype.card Color = 4)
  exact parent_reconstruct (reconstruct (graph.recolorOfEmbedding e.symm.toEmbedding small.some))

end
end FourColor.SharedPortTreeAdmitted
