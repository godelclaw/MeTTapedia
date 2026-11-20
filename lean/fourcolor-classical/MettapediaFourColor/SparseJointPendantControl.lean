import MettapediaFourColor.SparseDegreeListNativeControl
import MettapediaFourColor.JointPendantCarrierRepair

/-!
# A shared-pendant occurrence on the sparse selection control

The same actual sphere that defeats degree-only selection supplies a
cycle with shared pendant ports. Its complete cyclic stars certify the
induced active graph and every external neighbour. Joint reconstruction
uses the unbounded path law and a complete quotient field.
Universal supply and original-source reachability remain separate.
-/
namespace FourColor.SparseJointPendantControl
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap

noncomputable section
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

abbrev V := SparseDegreeListObstruction.Post.V
abbrev graph := SparseDegreeListObstruction.Post.graph
abbrev rotation := SparseDegreeListObstruction.Post.rotation

def other : Fin 3 → ℕ := ![0,0,1]

def pointValue : JointPendantCycleRepair.Vertex other → V
  | .inl i => ![19,22,26,30,33] i
  | .inr ⟨i,j⟩ => match i.val with
    | 0 => if j.val = 0 then 1 else 20
    | 1 => 2
    | 2 => 3
    | 3 => 4
    | _ => if j.val = 0 then 5 else 13

def point : JointPendantCycleRepair.graph other ↪g graph where
  toFun := pointValue
  inj' := by decide +kernel
  map_rel_iff' := by decide +kernel

def clusterSet : Finset V := {1,2,3,4,5,6,8,13,16,17,18,19,20,21,22,25,26,29,30,33}
def cluster : Set V := {v | v ∈ clusterSet}
instance : DecidablePred (· ∈ cluster) := fun v =>
  inferInstanceAs (Decidable (v ∈ clusterSet))
instance : DecidablePred (· ∈ Set.range point) := by
  intro v
  change Decidable (∃ i : JointPendantCycleRepair.Vertex other, point i = v)
  infer_instance

def clusterParent : V → V := ![
  18,18,17,26,29,18,19,18,20,18,18,18,18,18,
  18,18,13,1,18,18,1,22,19,18,18,30,6,18,
  18,5,33,18,18,18,18,18,18,18,18,18,18,18]
def clusterRank : V → ℕ := ![
  0,1,3,4,3,1,2,0,3,0,0,0,0,1,
  0,0,2,2,0,1,2,3,2,0,0,3,3,0,
  0,2,2,0,0,1,0,0,0,0,0,0,0,0]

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

def blocked (i : Fin 5) (_j : Fin (JointPendantCycleRepair.length other i)) : V :=
  if i.val = 0 then 12 else 34

def left : Fin 5 → V := ![12,23,27,31,34]
def right : Fin 5 → V := ![23,24,28,32,0]

def occurrence : JointPendantOccurrence.Data graph other where
  point := point
  cluster := cluster
  point_inside := by decide +kernel
  connected := cluster_connected
  rigid_independent := by decide +kernel
  blocked := blocked
  left := left
  right := right
  first_same := by decide +kernel
  shared := by decide +kernel
  left_outside := by decide +kernel
  right_outside := by decide +kernel
  left_adj := by decide +kernel
  right_adj := by decide +kernel
  ring_ports := by decide +kernel
  internal_ports := by decide +kernel
  leaf_ports := by decide +kernel

def exteriorParent : V → V := ![
  0,0,0,0,0,0,0,14,0,36,37,38,0,0,
  0,0,0,0,0,0,0,0,0,39,39,0,0,9,
  40,0,0,41,11,0,11,15,7,7,14,35,36,38]
def exteriorRank : V → ℕ := ![
  0,0,0,0,0,0,0,2,0,4,4,3,1,0,
  1,1,0,0,0,0,0,0,0,4,4,0,0,5,
  5,0,0,4,4,0,4,2,3,3,2,3,4,3]

theorem exterior_parents : ∀ v : V, v ∉ cluster → exteriorParent v ∉ cluster ∧
    (v ≠ 0 → graph.Adj v (exteriorParent v) ∧
      exteriorRank (exteriorParent v) < exteriorRank v) := by decide +kernel

theorem exterior_connected : (graph.induce clusterᶜ).Connected := by
  let root : {v : V // v ∉ cluster} := ⟨0, by decide +kernel⟩
  let parent' (v : {v : V // v ∉ cluster}) : {v : V // v ∉ cluster} :=
    ⟨exteriorParent v.val, (exterior_parents v.val v.property).1⟩
  apply RankedGraphConnectivity.connected _ root parent' (fun v => exteriorRank v.val)
  intro v different
  exact (exterior_parents v.val v.property).2 (fun same => different (Subtype.ext same))

theorem reconstruct (C : occurrence.source.Coloring Color) :
    ∃ full : graph.Coloring Color,
      ∀ v, v ∉ occurrence.active → full v = C (occurrence.quotient v) :=
  JointPendantRepair.reconstruct occurrence C

theorem actual_smaller_carrier :
    Hypermap.PlanarBridgelessPlainPrecubic
      (QuotientDartGeometry.carrier rotation SparseDegreeListObstruction.Post.triangular
        occurrence.quotient).dual ∧
      Nat.card {d : graph.Dart // QuotientDartGeometry.keep occurrence.quotient d} <
        Nat.card graph.Dart :=
  JointPendantCarrierRepair.smaller_admissible rotation
    SparseDegreeListObstruction.Post.triangular SparseDegreeListObstruction.Post.sphere
    occurrence exterior_connected

end
end FourColor.SparseJointPendantControl
