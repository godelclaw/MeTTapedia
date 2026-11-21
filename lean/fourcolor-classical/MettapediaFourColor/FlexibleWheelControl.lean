import MettapediaFourColor.FiniteStarRotation
import MettapediaFourColor.FlexibleWheelCarrierRepair

/-!
# A shared flexible spoke in an actual forty-vertex sphere

The literal data specifies complete cyclic stars, not colourings. The
rotation, triangular faces and spherical Euler identity are checked
independently of the colouring reconstruction.
-/
namespace FourColor.FlexibleWheelControl
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap

noncomputable section
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

abbrev V := Fin 40

def encodedRow (v : V) : ByteArray :=
  match v.val with
  | 0 => ByteArray.mk #[17, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18]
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
  | 18 => ByteArray.mk #[0, 19, 30, 29, 17]
  | 19 => ByteArray.mk #[0, 20, 31, 30, 18]
  | 20 => ByteArray.mk #[0, 21, 32, 31, 19]
  | 21 => ByteArray.mk #[0, 22, 33, 32, 20]
  | 22 => ByteArray.mk #[0, 23, 34, 33, 21]
  | 23 => ByteArray.mk #[0, 24, 35, 34, 22]
  | 24 => ByteArray.mk #[0, 25, 36, 35, 23]
  | 25 => ByteArray.mk #[0, 26, 37, 36, 24]
  | 26 => ByteArray.mk #[0, 27, 38, 37, 25]
  | 27 => ByteArray.mk #[0, 17, 39, 38, 26]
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
  | _ => ByteArray.empty

def star (v : V) : List V :=
  (encodedRow v).data.toList.map fun b => ⟨b.toNat % 40, by omega⟩

theorem symmetric : ∀ u v : V, v ∈ star u → u ∈ star v := by decide +kernel
theorem loopless : ∀ v : V, v ∉ star v := by decide +kernel
theorem nodup : ∀ v : V, (star v).Nodup := by decide +kernel

def graph := FiniteStarRotation.graph star symmetric loopless
instance : DecidableRel graph.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∈ star _))
instance : graph.LocallyFinite := fun v => Subtype.fintype (fun w => graph.Adj v w)

theorem steps : FiniteStarRotation.Steps star := by
  unfold FiniteStarRotation.Steps
  decide +kernel

def outer : graph.Dart := ⟨(0,17), by decide +kernel⟩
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
  0, 2, 7, 13, 14, 15, 16, 29, 32, 35, 37, 39, 31, 33,
  36, 38, 28, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  17, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 17]
def rank : V → ℕ := ![
  0, 5, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3,
  3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

theorem descending : ∀ v : V, v ≠ 0 → parent v ∈ star v ∧ rank (parent v) < rank v :=
  by decide +kernel

theorem connected : graph.Connected :=
  FiniteStarRotation.connected star symmetric loopless 0 parent rank descending

theorem degree_length (v : V) : graph.degree v = (star v).length :=
  FiniteStarRotation.degree_eq_length star symmetric loopless nodup v

theorem darts : Fintype.card graph.Dart = 228 := by
  calc
    _ = ∑ v : V, graph.degree v := graph.dart_card_eq_sum_degrees
    _ = ∑ v : V, (star v).length := Finset.sum_congr rfl (fun v _ => degree_length v)
    _ = _ := by decide +kernel

theorem sphere : SphericalSixStarSupply.Sphere graph rotation :=
  TriangularRotationSphere.of_dart_count rotation triangular connected cyclic
    (by change Fintype.card graph.Dart + 12 = 6 * Fintype.card V; rw [darts]; decide)

def slot : Fin 11 → V ⊕ Unit := ![
  .inl 28, .inl 38, .inl 38, .inl 36, .inl 36, .inr (), .inr (), .inl 32, .inl 32, .inl 30, .inl 30]

def pointValue : Fin 11 ⊕ Unit → V := Sum.elim
  ![17,27,26,25,24,23,22,21,20,19,18] (fun _ => 34)

def point : JointOddWheelOccurrence.graph slot ↪g graph where
  toFun := pointValue
  inj' := by decide +kernel
  map_rel_iff' := by decide +kernel

def clusterSet : Finset V := {0,17,18,19,20,21,22,23,24,25,26,27,29,31,33,34,35,37,39}
def cluster : Set V := {v | v ∈ clusterSet}
instance : DecidablePred (· ∈ cluster) := fun v =>
  inferInstanceAs (Decidable (v ∈ clusterSet))
instance : DecidablePred (· ∈ Set.range point) := by
  intro v
  change Decidable (∃ i : Fin 11 ⊕ Unit, point i = v)
  infer_instance

def clusterParent : V → V := ![
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 17, 0, 20, 0, 22, 23, 24, 0, 26, 0, 17]
def clusterRank : V → ℕ := ![
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  0, 2, 0, 2, 0, 2, 2, 2, 0, 2, 0, 2]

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
  1, 1, 1, 1, 1, 1, 1, 2, 3, 4, 5, 6, 2, 3,
  4, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  16, 1, 7, 1, 8, 1, 1, 1, 14, 1, 15, 1]
def exteriorRank : V → ℕ := ![
  0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  3, 0, 3, 0, 3, 0, 0, 0, 3, 0, 3, 0]

theorem exterior_parents : ∀ v : V, v ∉ cluster → exteriorParent v ∉ cluster ∧
    (v ≠ 1 → graph.Adj v (exteriorParent v) ∧
      exteriorRank (exteriorParent v) < exteriorRank v) := by decide +kernel

theorem exterior_connected : (graph.induce clusterᶜ).Connected := by
  let root : {v : V // v ∉ cluster} := ⟨1, by decide +kernel⟩
  let parent' (v : {v : V // v ∉ cluster}) : {v : V // v ∉ cluster} :=
    ⟨exteriorParent v.val, (exterior_parents v.val v.property).1⟩
  apply RankedGraphConnectivity.connected _ root parent' (fun v => exteriorRank v.val)
  intro v different
  exact (exterior_parents v.val v.property).2 (fun same => different (Subtype.ext same))

def occurrence : FlexibleWheel.Data graph where
  n := 9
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
  tip := 9
  ring_ports := by decide +kernel
  flex_ports := by decide +kernel

theorem reconstruct (C : occurrence.source.Coloring Color) :
    ∃ full : graph.Coloring Color,
      ∀ v, v ∉ occurrence.active → full v = C (occurrence.quotient v) :=
  FlexibleWheel.reconstruct occurrence C

theorem actual_smaller_carrier :
    Hypermap.PlanarBridgelessPlainPrecubic
      (QuotientDartGeometry.carrier rotation triangular occurrence.quotient).dual ∧
      Nat.card {d : graph.Dart // QuotientDartGeometry.keep occurrence.quotient d} <
        Nat.card graph.Dart :=
  FlexibleWheelCarrierRepair.smaller_admissible rotation triangular sphere
    occurrence exterior_connected

end
end FourColor.FlexibleWheelControl
