import MettapediaFourColor.FiniteStarRotation
import MettapediaFourColor.PairedTerminalWheelCarrierRepair

/-!
# An actual paired rim with a shared triangular terminal

The literal data specifies complete cyclic stars, not colourings. The
rotation, triangular faces and spherical Euler identity are checked
independently of the colouring reconstruction.
-/
namespace FourColor.PairedTerminalWheelControl
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap

noncomputable section
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

abbrev V := Fin 37

def encodedRow (v : V) : ByteArray :=
  match v.val with
  | 0 => ByteArray.mk #[1, 10, 5, 9, 4, 8, 3, 7, 2, 6]
  | 1 => ByteArray.mk #[0, 6, 27, 17, 36, 10]
  | 2 => ByteArray.mk #[0, 7, 29, 28, 6]
  | 3 => ByteArray.mk #[0, 8, 31, 30, 7]
  | 4 => ByteArray.mk #[0, 9, 33, 32, 8]
  | 5 => ByteArray.mk #[0, 10, 35, 34, 9]
  | 6 => ByteArray.mk #[0, 2, 28, 27, 1]
  | 7 => ByteArray.mk #[0, 3, 30, 29, 2]
  | 8 => ByteArray.mk #[0, 4, 32, 31, 3]
  | 9 => ByteArray.mk #[0, 5, 34, 33, 4]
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
  | _ => ByteArray.empty

def star (v : V) : List V :=
  (encodedRow v).data.toList.map fun b => ⟨b.toNat % 37, by omega⟩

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
  2, 7, 3, 8, 4, 9, 5, 5, 1]
def rank : V → ℕ := ![0,1,1,1,1,1,1,1,1,1,1,4,3,4,4,4,4,2,3,3,3,3,3,3,3,3,3,2,2,2,2,2,2,2,2,2,2]

theorem descending : ∀ v : V, v ≠ 0 → parent v ∈ star v ∧ rank (parent v) < rank v :=
  by decide +kernel

theorem connected : graph.Connected :=
  FiniteStarRotation.connected star symmetric loopless 0 parent rank descending

theorem degree_length (v : V) : graph.degree v = (star v).length :=
  FiniteStarRotation.degree_eq_length star symmetric loopless nodup v

theorem darts : Fintype.card graph.Dart = 210 := by
  calc
    _ = ∑ v : V, graph.degree v := graph.dart_card_eq_sum_degrees
    _ = ∑ v : V, (star v).length := Finset.sum_congr rfl (fun v _ => degree_length v)
    _ = _ := by decide +kernel

theorem sphere : SphericalSixStarSupply.Sphere graph rotation :=
  TriangularRotationSphere.of_dart_count rotation triangular connected cyclic
    (by change Fintype.card graph.Dart + 12 = 6 * Fintype.card V; rw [darts]; decide)

def pointValue : Fin 10 ⊕ Unit → V := Sum.elim
  ![5,9,4,8,3,7,2,6,1,10] (fun _ => 36)

def point : JointOddWheelOccurrence.graph (PairedTerminalWheel.slot 4) ↪g graph where
  toFun := pointValue
  inj' := by decide +kernel
  map_rel_iff' := by decide +kernel

def clusterSet : Finset V := {0,1,2,3,4,5,6,7,8,9,10,27,29,31,33,35,36}
def cluster : Set V := {v | v ∈ clusterSet}
instance : DecidablePred (· ∈ cluster) := fun v =>
  inferInstanceAs (Decidable (v ∈ clusterSet))
instance : DecidablePred (· ∈ Set.range point) := by
  intro v
  change Decidable (∃ i : Fin 10 ⊕ Unit, point i = v)
  infer_instance

def clusterParent : V → V := ![
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6,
  0, 7, 0, 8, 0, 9, 0, 5, 1]
def clusterRank : V → ℕ := ![
  0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2,
  0, 2, 0, 2, 0, 2, 0, 2, 2]

theorem cluster_parents : ∀ v : V, v ∈ cluster → clusterParent v ∈ cluster ∧
    (v ≠ 0 → graph.Adj v (clusterParent v) ∧
      clusterRank (clusterParent v) < clusterRank v) := by decide +kernel

theorem cluster_connected : (graph.induce cluster).Connected := by
  let root : cluster := ⟨0, by decide +kernel⟩
  let parent' (v : cluster) : cluster :=
    ⟨clusterParent v.val, (cluster_parents v.val v.property).1⟩
  apply RankedGraphConnectivity.connected _ root parent' (fun v => clusterRank v.val)
  intro v different
  exact (cluster_parents v.val v.property).2 (fun same => different (Subtype.ext same))

def exteriorParent : V → V := ![
  11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
  11, 11, 11, 12, 13, 14, 15, 16, 12, 13, 14, 15, 12, 11,
  22, 11, 23, 11, 24, 11, 25, 11, 11]
def exteriorRank : V → ℕ := ![
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1,
  1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0,
  3, 0, 3, 0, 3, 0, 3, 0, 0]

theorem exterior_parents : ∀ v : V, v ∉ cluster → exteriorParent v ∉ cluster ∧
    (v ≠ 11 → graph.Adj v (exteriorParent v) ∧
      exteriorRank (exteriorParent v) < exteriorRank v) := by decide +kernel

theorem exterior_connected : (graph.induce clusterᶜ).Connected := by
  let root : {v : V // v ∉ cluster} := ⟨11, by decide +kernel⟩
  let parent' (v : {v : V // v ∉ cluster}) : {v : V // v ∉ cluster} :=
    ⟨exteriorParent v.val, (exterior_parents v.val v.property).1⟩
  apply RankedGraphConnectivity.connected _ root parent' (fun v => exteriorRank v.val)
  intro v different
  exact (exterior_parents v.val v.property).2 (fun same => different (Subtype.ext same))

def ports : Fin 4 → V := ![34,32,30,28]

def occurrence : PairedTerminalWheel.Data graph where
  pairs := 4
  port := ports
  point := point
  cluster := cluster
  point_inside := by decide +kernel
  connected := cluster_connected
  rigid_independent := by decide +kernel
  port_outside := by decide +kernel
  port_attached := by decide +kernel
  left := 17
  right := 26
  left_outside := by decide +kernel
  right_outside := by decide +kernel
  left_attached := by decide +kernel
  right_attached := by decide +kernel
  tips_adjacent := by decide +kernel
  ring_ports := by decide +kernel
  flex_ports := by decide +kernel

theorem reconstruct (C : occurrence.source.Coloring Color) :
    ∃ full : graph.Coloring Color,
      ∀ v, v ∉ occurrence.active → full v = C (occurrence.quotient v) :=
  PairedTerminalWheel.reconstruct occurrence C

theorem actual_smaller_carrier :
    Hypermap.PlanarBridgelessPlainPrecubic
      (QuotientDartGeometry.carrier rotation triangular occurrence.quotient).dual ∧
      Nat.card {d : graph.Dart // QuotientDartGeometry.keep occurrence.quotient d} <
        Nat.card graph.Dart :=
  PairedTerminalWheelCarrierRepair.smaller_admissible rotation triangular sphere
    occurrence exterior_connected

end
end FourColor.PairedTerminalWheelControl
