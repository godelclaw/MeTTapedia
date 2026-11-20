import MettapediaFourColor.SparseOddWheelControl
import MettapediaFourColor.CoherentThetaCarrierRepair

/-!
# Joint reconstruction after an edge flip in the sparse control

Four cyclic stars differ from the earlier sparse control. The joint active
region includes a previously retained shared vertex and has a theta with a
spoke as its exact induced graph. All ports, exterior edges and connectivity
are checked from the literal rotation independently of colouring.

This consumer is not a universal supply theorem. Reachability from an
original five/six triangulation is not assumed or proved.
-/
namespace FourColor.FlippedSparseThetaControl
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap

noncomputable section
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

abbrev V := SparseOddWheelControl.V

def encodedRow (v : V) : ByteArray :=
  match v.val with
  | 8 => ByteArray.mk #[12,15,35,39,23,20]
  | 12 => ByteArray.mk #[0,15,8,20,1,18]
  | 15 => ByteArray.mk #[0,14,35,8,12]
  | 20 => ByteArray.mk #[1,12,8,23,17]
  | _ => SparseOddWheelControl.encodedRow v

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

def parent : V → V := SparseOddWheelControl.parent
def rank : V → ℕ := SparseOddWheelControl.rank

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

def pointValue : CoherentThetaListRepair.Vertex 2 → V
  | none => 14
  | some (.inl false) => 19
  | some (.inl true) => 33
  | some (.inr (.inl i)) => ![1,12,0,13,5] i
  | some (.inr (.inr i)) => ![22,26,30] i

def point : CoherentThetaListRepair.graph 2 ↪g graph where
  toFun := pointValue
  inj' := by decide +kernel
  map_rel_iff' := by decide +kernel

def clusterSet : Finset V := insert 26 SparseOddWheelControl.clusterSet
def cluster : Set V := {v | v ∈ clusterSet}
instance : DecidablePred (· ∈ cluster) := fun v =>
  inferInstanceAs (Decidable (v ∈ clusterSet))
instance : DecidablePred (· ∈ Set.range point) := by
  intro v
  change Decidable (∃ i : CoherentThetaListRepair.Vertex 2, point i = v)
  infer_instance

def clusterParent (v : V) : V :=
  if v = 26 then 22 else SparseOddWheelControl.clusterParent v
def clusterRank (v : V) : ℕ :=
  if v = 26 then 3 else SparseOddWheelControl.clusterRank v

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

def outside : Fin 7 → V := ![20,8,35,38,34,11,32]
def bottom : Fin 3 → V := ![2,3,4]

def occurrence : CoherentThetaOccurrence.Data graph 2 where
  point := point
  cluster := cluster
  point_inside := by decide +kernel
  connected := cluster_connected
  rigid_independent := by decide +kernel
  outside := outside
  bottom := bottom
  outside_cluster := by decide +kernel
  bottom_cluster := by decide +kernel
  outside_attached := by decide +kernel
  bottom_attached := by decide +kernel
  edges := by decide +kernel
  ports := by decide +kernel

def exteriorParent : V → V := SparseOddWheelControl.exteriorParent
def exteriorRank : V → ℕ := SparseOddWheelControl.exteriorRank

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
  CoherentThetaRepair.reconstruct occurrence C

theorem actual_smaller_carrier :
    Hypermap.PlanarBridgelessPlainPrecubic
      (QuotientDartGeometry.carrier rotation triangular occurrence.quotient).dual ∧
      Nat.card {d : graph.Dart // QuotientDartGeometry.keep occurrence.quotient d} <
        Nat.card graph.Dart :=
  CoherentThetaCarrierRepair.smaller_admissible rotation triangular sphere
    occurrence exterior_connected

end
end FourColor.FlippedSparseThetaControl
