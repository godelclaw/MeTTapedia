import MettapediaFourColor.FiniteStarRotation
import MettapediaFourColor.JointOddWheelCarrierRepair

/-!
# Actual joint odd-wheel reduction on the preserved sparse native control

The forty-two-vertex sphere is the actual child of the saved single-ear
control. Its mixed rim has four degree-five and three degree-six vertices.
The larger two-layer operation is supplied by complete cyclic stars and
actual incidences, independently of any colouring. The unbounded joint
boundary theorem reconstructs from every complete quotient field.

This finite geometric consumer proves no universal source supply and no
reachability of this control from an original five/six sphere.
-/
namespace FourColor.SparseOddWheelControl
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap

noncomputable section
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

abbrev V := Fin 42

def encodedRow (v : V) : ByteArray :=
  match v.val with
  | 0 => ByteArray.mk #[12, 18, 13, 16, 14, 15]
  | 1 => ByteArray.mk #[12, 20, 17, 19, 18]
  | 2 => ByteArray.mk #[17, 23, 24, 21, 22]
  | 3 => ByteArray.mk #[21, 27, 28, 25, 26]
  | 4 => ByteArray.mk #[25, 31, 32, 29, 30]
  | 5 => ByteArray.mk #[13, 18, 33, 29, 34]
  | 6 => ByteArray.mk #[19, 22, 26, 30, 33]
  | 7 => ByteArray.mk #[14, 38, 37, 36, 35]
  | 8 => ByteArray.mk #[15, 35, 39, 23, 20]
  | 9 => ByteArray.mk #[24, 39, 36, 40, 27]
  | 10 => ByteArray.mk #[28, 40, 37, 41, 31]
  | 11 => ByteArray.mk #[16, 34, 32, 41, 38]
  | 12 => ByteArray.mk #[0, 15, 20, 1, 18]
  | 13 => ByteArray.mk #[0, 18, 5, 34, 16]
  | 14 => ByteArray.mk #[0, 16, 38, 7, 35, 15]
  | 15 => ByteArray.mk #[0, 14, 35, 8, 20, 12]
  | 16 => ByteArray.mk #[0, 13, 34, 11, 38, 14]
  | 17 => ByteArray.mk #[1, 20, 23, 2, 22, 19]
  | 18 => ByteArray.mk #[0, 12, 1, 19, 33, 5, 13]
  | 19 => ByteArray.mk #[1, 17, 22, 6, 33, 18]
  | 20 => ByteArray.mk #[1, 12, 15, 8, 23, 17]
  | 21 => ByteArray.mk #[2, 24, 27, 3, 26, 22]
  | 22 => ByteArray.mk #[2, 21, 26, 6, 19, 17]
  | 23 => ByteArray.mk #[2, 17, 20, 8, 39, 24]
  | 24 => ByteArray.mk #[2, 23, 39, 9, 27, 21]
  | 25 => ByteArray.mk #[3, 28, 31, 4, 30, 26]
  | 26 => ByteArray.mk #[3, 25, 30, 6, 22, 21]
  | 27 => ByteArray.mk #[3, 21, 24, 9, 40, 28]
  | 28 => ByteArray.mk #[3, 27, 40, 10, 31, 25]
  | 29 => ByteArray.mk #[4, 32, 34, 5, 33, 30]
  | 30 => ByteArray.mk #[4, 29, 33, 6, 26, 25]
  | 31 => ByteArray.mk #[4, 25, 28, 10, 41, 32]
  | 32 => ByteArray.mk #[4, 31, 41, 11, 34, 29]
  | 33 => ByteArray.mk #[5, 18, 19, 6, 30, 29]
  | 34 => ByteArray.mk #[5, 29, 32, 11, 16, 13]
  | 35 => ByteArray.mk #[7, 36, 39, 8, 15, 14]
  | 36 => ByteArray.mk #[7, 37, 40, 9, 39, 35]
  | 37 => ByteArray.mk #[7, 38, 41, 10, 40, 36]
  | 38 => ByteArray.mk #[7, 14, 16, 11, 41, 37]
  | 39 => ByteArray.mk #[8, 35, 36, 9, 24, 23]
  | 40 => ByteArray.mk #[9, 36, 37, 10, 28, 27]
  | 41 => ByteArray.mk #[10, 37, 38, 11, 32, 31]
  | _ => ByteArray.empty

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

def parent : V → V := ![
  0, 12, 23, 21, 30, 18, 19, 14, 15, 36, 41, 16, 0, 0,
  0, 0, 0, 20, 0, 18, 12, 22, 19, 20, 23, 30, 22, 24,
  25, 33, 33, 32, 34, 18, 13, 14, 7, 38, 16, 35, 37, 11]
def rank : V → ℕ := ![
  0, 2, 4, 5, 4, 2, 3, 2, 2, 4, 4, 2, 1, 1,
  1, 1, 1, 3, 1, 2, 2, 4, 3, 3, 4, 4, 4, 5,
  5, 3, 3, 4, 3, 2, 2, 2, 3, 3, 2, 3, 4, 3]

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

def slot : Fin 7 → V ⊕ Fin 3 := ![.inr 0, .inl 20, .inl 20,
  .inr 1, .inr 2, .inl 34, .inl 34]

def pointValue : Fin 7 ⊕ Fin 3 → V := Sum.elim
  ![0,12,1,19,33,5,13] ![14,22,30]

def point : JointOddWheelOccurrence.graph slot ↪g graph where
  toFun := pointValue
  inj' := by decide +kernel
  map_rel_iff' := by decide +kernel

def clusterSet : Finset V := {0,1,5,6,7,12,13,14,15,16,17,18,19,21,22,25,29,30,33}
def cluster : Set V := {v | v ∈ clusterSet}
instance : DecidablePred (· ∈ cluster) := fun v =>
  inferInstanceAs (Decidable (v ∈ clusterSet))
instance : DecidablePred (· ∈ Set.range point) := by
  intro v
  change Decidable (∃ i : Fin 7 ⊕ Fin 3, point i = v)
  infer_instance

def clusterParent : V → V := ![
  18, 18, 18, 18, 18, 18, 19, 14, 18, 18, 18, 18, 18, 18,
  0, 0, 0, 1, 18, 18, 18, 22, 19, 18, 18, 30, 18, 18,
  18, 33, 33, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18]
def clusterRank : V → ℕ := ![
  1, 1, 0, 0, 0, 1, 2, 3, 0, 0, 0, 0, 1, 1,
  2, 2, 2, 2, 0, 1, 0, 3, 2, 0, 0, 3, 0, 0,
  0, 2, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]

theorem cluster_parents : ∀ v : V, v ∈ cluster → clusterParent v ∈ cluster ∧
    (v ≠ 18 → graph.Adj v (clusterParent v) ∧
      clusterRank (clusterParent v) < clusterRank v) := by decide +kernel

theorem cluster_connected : (graph.induce cluster).Connected := by
  let root : cluster := ⟨18, by decide +kernel⟩
  let parent' (v : cluster) : cluster :=
    ⟨clusterParent v.val, (cluster_parents v.val v.property).1⟩
  apply RankedGraphConnectivity.connected _ root parent' (fun v => clusterRank v.val)
  intro v different
  exact (cluster_parents v.val v.property).2 (fun same => different (Subtype.ext same))

def boundary : Fin 9 → V := ![35,8,23,2,26,4,32,11,38]
def left : Fin 3 → Fin 9 := ![8,3,4]
def right : Fin 3 → Fin 9 := ![0,4,5]

def occurrence : JointOddWheelOccurrence.Data graph where
  n := 5
  m := 7
  Aux := Fin 3
  slot := slot
  point := point
  cluster := cluster
  point_inside := by decide +kernel
  connected := cluster_connected
  rigid_independent := by decide +kernel
  retained_outside := by decide +kernel
  retained_attached := by decide +kernel
  anchor := by decide +kernel
  used := by decide +kernel
  boundary := boundary
  boundary_outside := by decide +kernel
  boundary_attached := by decide +kernel
  left := left
  right := right
  left_adj := by decide +kernel
  right_adj := by decide +kernel
  odd := by decide
  link := by decide +kernel
  cover := by decide +kernel
  ring_ports := by decide +kernel
  aux_ports := by decide +kernel

def exteriorParent : V → V := ![
  2, 2, 2, 27, 31, 2, 2, 2, 23, 24, 40, 38, 2, 2,
  2, 2, 2, 2, 2, 2, 23, 2, 2, 2, 2, 2, 3, 24,
  27, 2, 2, 28, 31, 2, 32, 8, 39, 36, 37, 23, 9, 37]
def exteriorRank : V → ℕ := ![
  0, 0, 0, 3, 5, 0, 0, 0, 2, 2, 4, 6, 0, 0,
  0, 0, 0, 0, 0, 0, 2, 0, 0, 1, 1, 0, 4, 2,
  3, 0, 0, 4, 5, 0, 6, 3, 3, 4, 5, 2, 3, 5]

theorem exterior_parents : ∀ v : V, v ∉ cluster → exteriorParent v ∉ cluster ∧
    (v ≠ 2 → graph.Adj v (exteriorParent v) ∧
      exteriorRank (exteriorParent v) < exteriorRank v) := by decide +kernel

theorem exterior_connected : (graph.induce clusterᶜ).Connected := by
  let root : {v : V // v ∉ cluster} := ⟨2, by decide +kernel⟩
  let parent' (v : {v : V // v ∉ cluster}) : {v : V // v ∉ cluster} :=
    ⟨exteriorParent v.val, (exterior_parents v.val v.property).1⟩
  apply RankedGraphConnectivity.connected _ root parent' (fun v => exteriorRank v.val)
  intro v different
  exact (exterior_parents v.val v.property).2 (fun same => different (Subtype.ext same))

theorem reconstruct (C : occurrence.source.Coloring Color) :
    ∃ full : graph.Coloring Color,
      ∀ v, v ∉ occurrence.active → full v = C (occurrence.quotient v) :=
  JointOddWheelRepair.reconstruct occurrence C

theorem actual_smaller_carrier :
    Hypermap.PlanarBridgelessPlainPrecubic
      (QuotientDartGeometry.carrier rotation triangular occurrence.quotient).dual ∧
      Nat.card {d : graph.Dart // QuotientDartGeometry.keep occurrence.quotient d} <
        Nat.card graph.Dart :=
  JointOddWheelCarrierRepair.smaller_admissible rotation triangular sphere
    occurrence exterior_connected

end
end FourColor.SparseOddWheelControl
