import MettapediaFourColor.SharedPortTreeGeometry
import MettapediaFourColor.JointTreeRepair

/-!
# A branching-tree occurrence after the shared-port flip

The active tree has three genuine junctions. All outside observations,
rigid vertices and induced edges are supplied by the actual cyclic stars.
The occurrence contains no colouring or successful repair premise.
-/
namespace FourColor.SharedPortTreeOccurrence
open SimpleGraph TreeBoundaryRepair TreeBoundaryGraph
open Mettapedia.GraphTheory.FourColor ExceptionalOverlap

noncomputable section
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

abbrev V := SharedPortTreeGeometry.Post.V
abbrev graph := SharedPortTreeGeometry.Post.graph
abbrev rotation := SharedPortTreeGeometry.Post.rotation

def third : Shape := .step (.step (.step (.fork .leaf (.fork (.step .leaf) (.step .leaf)))))

def forkPoint : Vertex (.fork (.step .leaf) (.step .leaf)) → V
  | none => 21
  | some (.inl none) => 27
  | some (.inl (some _)) => 9
  | some (.inr none) => 26
  | some (.inr (some _)) => 6

def endPoint : Vertex (.fork .leaf (.fork (.step .leaf) (.step .leaf))) → V
  | none => 2
  | some (.inl _) => 23
  | some (.inr v) => forkPoint v

def thirdPoint : Vertex third → V
  | none => 12
  | some none => 1
  | some (some none) => 17
  | some (some (some v)) => endPoint v

def pointValue : Junction .leaf .leaf third → V
  | none => 0
  | some (.inl _) => 13
  | some (.inr (.inl _)) => 14
  | some (.inr (.inr v)) => thirdPoint v

def point : junctionGraph .leaf .leaf third ↪g graph where
  toFun := pointValue
  inj' := by decide +kernel
  map_rel_iff' := by decide +kernel

def clusterSet : Finset V := {0,1,2,3,6,9,12,13,14,15,16,17,18,20,21,22,23,24,26,27,30,40}
def cluster : Set V := {v | v ∈ clusterSet}
instance : DecidablePred (· ∈ cluster) := fun v =>
  inferInstanceAs (Decidable (v ∈ clusterSet))
instance : DecidablePred (· ∈ Set.range point) := by
  intro v
  change Decidable (∃ i : Junction .leaf .leaf third, point i = v)
  infer_instance

def left : Observation V .leaf := (5,34)
def middle : Observation V .leaf := (7,38)
def right : Observation V third := (8,(19,(19,((8,39),((28,(39,36)),(25,(19,33)))))))

def clusterParent : V → V := ![
  18,18,17,21,18,18,22,18,18,24,18,18,18,18,
  0,0,0,1,18,18,1,2,17,20,2,18,22,21,
  18,18,6,18,18,18,18,18,18,18,18,18,27,18]
def clusterRank : V → ℕ := ![
  1,1,3,5,0,0,4,0,0,5,0,0,1,1,
  2,2,2,2,0,0,2,4,3,3,4,0,4,5,
  0,0,5,0,0,0,0,0,0,0,0,0,6,0]

theorem cluster_parents : ∀ v : V, v ∈ cluster → clusterParent v ∈ cluster ∧
    (v ≠ 18 → graph.Adj v (clusterParent v) ∧
      clusterRank (clusterParent v) < clusterRank v) := by decide +kernel

theorem cluster_connected : (graph.induce cluster).Connected := by
  let root : cluster := ⟨18,by decide +kernel⟩
  let parent' (v : cluster) : cluster :=
    ⟨clusterParent v.val,(cluster_parents v.val v.property).1⟩
  apply RankedGraphConnectivity.connected _ root parent' (fun v => clusterRank v.val)
  intro v different
  exact (cluster_parents v.val v.property).2 (fun same => different (Subtype.ext same))

def occurrence : JointTreeRepair.Data graph .leaf .leaf third where
  point := point
  cluster := cluster
  point_inside := by decide +kernel
  connected := cluster_connected
  rigid_independent := by decide +kernel
  left := left
  middle := middle
  right := right
  complete_ports := by decide +kernel

def exteriorParent : V → V := ![
  4,4,4,4,4,29,4,37,35,4,31,32,4,4,
  4,4,4,4,4,33,4,4,4,4,4,4,4,4,
  25,4,4,4,4,29,29,7,37,10,41,36,4,31]
def exteriorRank : V → ℕ := ![
  0,0,0,0,0,2,0,4,6,0,2,2,0,0,
  0,0,0,0,0,3,0,0,0,0,0,1,0,0,
  2,1,0,1,1,2,2,5,4,3,3,5,0,2]

theorem exterior_parents : ∀ v : V, v ∉ cluster → exteriorParent v ∉ cluster ∧
    (v ≠ 4 → graph.Adj v (exteriorParent v) ∧
      exteriorRank (exteriorParent v) < exteriorRank v) := by decide +kernel

theorem exterior_connected : (graph.induce clusterᶜ).Connected := by
  let root : {v : V // v ∉ cluster} := ⟨4,by decide +kernel⟩
  let parent' (v : {v : V // v ∉ cluster}) : {v : V // v ∉ cluster} :=
    ⟨exteriorParent v.val,(exterior_parents v.val v.property).1⟩
  apply RankedGraphConnectivity.connected _ root parent' (fun v => exteriorRank v.val)
  intro v different
  exact (exterior_parents v.val v.property).2 (fun same => different (Subtype.ext same))

end
end FourColor.SharedPortTreeOccurrence
