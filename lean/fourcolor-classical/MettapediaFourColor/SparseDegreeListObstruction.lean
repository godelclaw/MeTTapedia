import MettapediaFourColor.FlippedSparseThetaControl
import MettapediaFourColor.NativeSimpleCore
import MettapediaFourColor.NativeThreeFringeSupply
import MettapediaFourColor.EulerianSimpleColouring

/-!
# Spherical geometry for the sparse degree-list selection control

Two edge flips preserve the five/six offcore profile. Restoring one actual
triangular ear gives a spherical native map in the saturated one-ear frame.
Deleting that ear returns the forty-two-vertex control. The separate
finite program checks concern independent-set selection, not colouring.
No original-source reachability or universal reduction is asserted.
-/
namespace FourColor.SparseDegreeListObstruction
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness EulerianSphere ExceptionalOverlap

noncomputable section
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

namespace Post
abbrev V := Fin 42

def encodedRow (v : V) : ByteArray :=
  match v.val with
  | 7 => ByteArray.mk #[14,38,37,36,35,15]
  | 14 => ByteArray.mk #[0,16,38,7,15]
  | 15 => ByteArray.mk #[0,14,7,35,8,12]
  | 35 => ByteArray.mk #[7,36,39,8,15]
  | _ => FlippedSparseThetaControl.encodedRow v

def star (v : V) : List V :=
  (encodedRow v).data.toList.map fun b => ⟨b.toNat % 42, by omega⟩

theorem symmetric : ∀ u v : V, v ∈ star u → u ∈ star v := by decide +kernel
theorem loopless : ∀ v : V, v ∉ star v := by decide +kernel
theorem nodup : ∀ v : V, (star v).Nodup := by decide +kernel

def graph := FiniteStarRotation.graph star symmetric loopless
instance : DecidableRel graph.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∈ star _))
instance : graph.LocallyFinite := fun v => Subtype.fintype (fun w => graph.Adj v w)

theorem steps : FiniteStarRotation.Steps star := by
  unfold FiniteStarRotation.Steps
  decide +kernel

def outer : graph.Dart := ⟨(0,12), by decide +kernel⟩
def rotation := FiniteStarRotation.rotation star symmetric loopless steps outer

theorem reaches : ∀ u : V, (star u).all (fun v => (star u).all (fun w =>
    decide (FiniteStarRotation.walk star u
      (((star u).idxOf w + (star u).length - (star u).idxOf v) %
        (star u).length) v = w))) = true := by
  intro u
  fin_cases u <;> decide +kernel

theorem cyclic : rotation.IsVertexwiseCyclic :=
  FiniteStarRotation.cyclic star symmetric loopless steps outer reaches

theorem triangular : Triangular rotation := by
  unfold Triangular
  decide +kernel

def parent (v : V) : V :=
  if v = 35 then 8 else SparseOddWheelControl.parent v
def rank (v : V) : ℕ :=
  if v = 35 then 3 else if v = 39 then 4 else SparseOddWheelControl.rank v

theorem descending : ∀ v : V, v ≠ 0 → parent v ∈ star v ∧ rank (parent v) < rank v :=
  by decide +kernel

theorem connected : graph.Connected :=
  FiniteStarRotation.connected star symmetric loopless 0 parent rank descending

theorem degree_length (v : V) : graph.degree v = (star v).length :=
  FiniteStarRotation.degree_eq_length star symmetric loopless nodup v

theorem darts : Fintype.card graph.Dart = 240 := by
  calc
    _ = ∑ v : V, graph.degree v := graph.dart_card_eq_sum_degrees
    _ = ∑ v : V, (star v).length := Finset.sum_congr rfl (fun v _ => degree_length v)
    _ = _ := by decide +kernel

theorem sphere : SphericalSixStarSupply.Sphere graph rotation :=
  TriangularRotationSphere.of_dart_count rotation triangular connected cyclic
    (by change Fintype.card graph.Dart + 12 = 6 * Fintype.card V; rw [darts]; decide)
def core : V := 18

theorem degree_profile : graph.degree core = 7 ∧
    ∀ v, v ≠ core → graph.degree v = 5 ∨ graph.degree v = 6 := by
  simp_rw [degree_length]
  decide +kernel

end Post

namespace Parent
abbrev V := Fin 43

def encodedRow (v : V) : ByteArray :=
  match v.val with
  | 5 => ByteArray.mk #[13,42,18,33,29,34]
  | 13 => ByteArray.mk #[0,18,42,5,34,16]
  | 18 => ByteArray.mk #[0,12,1,19,33,5,42,13]
  | 42 => ByteArray.mk #[5,13,18]
  | _ => if h : v.val < 42 then Post.encodedRow ⟨v.val,h⟩ else ByteArray.empty

def star (v : V) : List V :=
  (encodedRow v).data.toList.map fun b => ⟨b.toNat % 43, by omega⟩

theorem symmetric : ∀ u v : V, v ∈ star u → u ∈ star v := by decide +kernel
theorem loopless : ∀ v : V, v ∉ star v := by decide +kernel
theorem nodup : ∀ v : V, (star v).Nodup := by decide +kernel

def graph := FiniteStarRotation.graph star symmetric loopless
instance : DecidableRel graph.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∈ star _))
instance : graph.LocallyFinite := fun v => Subtype.fintype (fun w => graph.Adj v w)

theorem steps : FiniteStarRotation.Steps star := by
  unfold FiniteStarRotation.Steps
  decide +kernel

def outer : graph.Dart := ⟨(0,12), by decide +kernel⟩
def rotation := FiniteStarRotation.rotation star symmetric loopless steps outer

theorem reaches : ∀ u : V, (star u).all (fun v => (star u).all (fun w =>
    decide (FiniteStarRotation.walk star u
      (((star u).idxOf w + (star u).length - (star u).idxOf v) %
        (star u).length) v = w))) = true := by
  intro u
  fin_cases u <;> decide +kernel

theorem cyclic : rotation.IsVertexwiseCyclic :=
  FiniteStarRotation.cyclic star symmetric loopless steps outer reaches

theorem triangular : Triangular rotation := by
  unfold Triangular
  decide +kernel

def parent (v : V) : V :=
  if h : v.val < 42 then ⟨(Post.parent ⟨v.val,h⟩).val, by omega⟩ else 18
def rank (v : V) : ℕ :=
  if h : v.val < 42 then Post.rank ⟨v.val,h⟩ else 2

theorem descending : ∀ v : V, v ≠ 0 → parent v ∈ star v ∧ rank (parent v) < rank v :=
  by decide +kernel

theorem connected : graph.Connected :=
  FiniteStarRotation.connected star symmetric loopless 0 parent rank descending

theorem degree_length (v : V) : graph.degree v = (star v).length :=
  FiniteStarRotation.degree_eq_length star symmetric loopless nodup v

theorem darts : Fintype.card graph.Dart = 246 := by
  calc
    _ = ∑ v : V, graph.degree v := graph.dart_card_eq_sum_degrees
    _ = ∑ v : V, (star v).length := Finset.sum_congr rfl (fun v _ => degree_length v)
    _ = _ := by decide +kernel

theorem sphere : SphericalSixStarSupply.Sphere graph rotation :=
  TriangularRotationSphere.of_dart_count rotation triangular connected cyclic
    (by change Fintype.card graph.Dart + 12 = 6 * Fintype.card V; rw [darts]; decide)
def core : V := 18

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

theorem odd_exact :
    (NativeCoreParity.oddOutside rotation.toRotationSystem core).card = 12 := by
  simp only [NativeCoreParity.oddOutside,native_degree,degree_length]
  decide +kernel

theorem one_ear : NativeThreeFringeSupply.threes rotation.toRotationSystem core = {42} := by
  ext v
  simp only [NativeThreeFringeSupply.threes,Finset.mem_filter,Finset.mem_univ,
    true_and,Finset.mem_singleton,native_degree,degree_length]
  fin_cases v <;> decide +kernel

theorem fringe : ∃ v, graph.Adj core v ∧ graph.degree v ≤ 4 := by
  simp_rw [degree_length]
  decide +kernel

theorem isolated : ∀ v : V, v ≠ core → graph.degree v = 3 →
    ∀ w : V, w ≠ core → graph.Adj v w → graph.degree w = 6 := by
  simp_rw [degree_length]
  decide +kernel

theorem away : NativeSimpleCore.Away rotation.toRotationSystem core :=
  NativeSimpleCore.away_of_simple _ core
    (fun a b first last => SimpleGraph.Dart.ext a b (Prod.ext first last))

theorem frame : EulerianSphere.Geometry rotation.toRotationSystem ∧
    (∀ v, 3 ≤ degree rotation.toRotationSystem v) ∧
    (∀ v, v ≠ core → degree rotation.toRotationSystem v ≤ 6) ∧
    (∀ v, v ≠ core → ¬ (rotationPrimalGraph rotation.toRotationSystem).Adj core v →
      5 ≤ degree rotation.toRotationSystem v) ∧
    (NativeCoreParity.oddOutside rotation.toRotationSystem core).card = 12 ∧
    degree rotation.toRotationSystem core = 8 ∧
    (NativeThreeFringeSupply.threes rotation.toRotationSystem core).card = 1 ∧
    (∃ v, (rotationPrimalGraph rotation.toRotationSystem).Adj core v ∧
      degree rotation.toRotationSystem v ≤ 4) ∧
    NativeSimpleCore.Away rotation.toRotationSystem core := by
  refine ⟨EulerianSphere.ofSimple rotation sphere,?_,?_,?_,odd_exact,?_,?_,?_,away⟩
  · simpa only [native_degree] using minimum
  · simpa only [native_degree] using upper
  · simpa only [native_degree,native_primal] using remote
  · rw [native_degree,degree_length]
    decide +kernel
  · rw [one_ear,Finset.card_singleton]
  · simpa only [native_degree,native_primal] using fringe

def retained (v : Post.V) : V := ⟨v.val, by have := v.isLt; omega⟩

theorem retained_edges : ∀ u v : Post.V,
    Post.graph.Adj u v ↔ graph.Adj (retained u) (retained v) := by decide +kernel

theorem retained_surjective : ∀ v : V, v ≠ 42 → ∃ w : Post.V, retained w = v := by
  intro v different
  have bound : v.val < 42 := by
    have := v.isLt
    have ne : v.val ≠ 42 := fun same => different (Fin.ext same)
    omega
  exact ⟨⟨v.val,bound⟩,Fin.ext rfl⟩

end Parent
end
end FourColor.SparseDegreeListObstruction
