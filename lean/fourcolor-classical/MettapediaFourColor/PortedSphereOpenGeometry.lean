import MettapediaFourColor.PortedSphereOpenFaces
import Mathlib.Combinatorics.SimpleGraph.Metric

/-! # Connectivity and Euler budget of the exposed disk -/

namespace FourColor.PortedSphereOpen

open SimpleGraph AnnularCapData PortedSphereData
set_option backward.isDefEq.respectTransparency false

variable (M : PortedSphereData.Certified) (T : Fin 5 → CapData)

def geometricParent : Vertex M T → Vertex M T
  | .inl u => .inl (M.parent u)
  | .inr ⟨p,v⟩ => if v=(T p).gate then .inl (M.ring p.succ 0)
      else .inr ⟨p,(T p).parent v⟩
def geometricRank : Vertex M T → ℕ
  | .inl u => M.rank u
  | .inr ⟨p,v⟩ => M.rankBound+1+(T p).rank v

theorem geometric_descending (v : Vertex M T) (different : v ≠ .inl M.root) :
    (graph M T).Adj v (geometricParent M T v) ∧
      geometricRank M T (geometricParent M T v) < geometricRank M T v := by
  rcases v with u | ⟨p,v⟩
  · exact M.tree u (fun same => different (congrArg Sum.inl same))
  · by_cases at_gate : v = (T p).gate
    · subst v
      constructor
      · have edge : (graph M T).Adj (.inr ⟨p,(T p).gate⟩) (.inl (M.ring p.succ 0)) :=
          ⟨0,rfl,(T p).gateAttached false⟩
        simpa [geometricParent] using edge
      · have bounded := M.rankSmall (M.ring p.succ 0)
        simp only [geometricParent,geometricRank,ite_true]
        omega
    · have step := (T p).tree v at_gate
      constructor
      · simpa [geometricParent,at_gate,graph,embed,PortedSphereAssembly.graph,
          PortedSphereAssembly.child,PortedSphereAssembly.adjacent,filled] using step.1
      · simp only [geometricParent,geometricRank,ite_eq_right at_gate]
        omega

theorem connected : (graph M T).Connected :=
  RankedGraphConnectivity.connected _ (.inl M.root) (geometricParent M T) (geometricRank M T)
    (geometric_descending M T)

theorem vertex_count : Fintype.card (Vertex M T) = M.size+∑ p, (T p).size := by
  simp only [Vertex,Core,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin]

theorem child_balance : (∑ p : Fin 5, ∑ v, ((T p).template false v).length)+30 =
    6*∑ p : Fin 5, (T p).size := by
  have combined : (∑ p : Fin 5, ((∑ v, ((T p).template false v).length)+6)) =
      ∑ p : Fin 5, 6*(T p).size :=
    Finset.sum_congr rfl (fun p _ => (T p).lengthBalance false)
  simpa only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Finset.mul_sum,Nat.cast_id,Nat.reduceMul] using combined

theorem length_balance (turn : Column) (side : Bool) :
    (∑ v : Vertex M T, (template M T turn side v).length)+6 =
      6*Fintype.card (Vertex M T) := by
  rw [vertex_count]
  simp only [template,List.length_map,Vertex,Fintype.sum_sum_type,Fintype.sum_sigma,
    embed,PortedSphereAssembly.star,filled,Fin.cases_succ,PortedSphereAssembly.child]
  have mesh := M.balance
  have caps := child_balance T
  omega

def gate (turn : Column) : Vertex M T := .inl (M.ring 0 turn)

theorem gate_attached (turn : Column) (side : Bool) : attach M T turn side (gate M T turn) 0 := by
  cases side
  · apply (boundary_adjacent M T turn false _ 0).mp
    apply Or.inr
    congr 1
    exact (by decide +kernel : ∀ turn : Column, turn = rootColumn turn false 0) turn
  · apply (boundary_adjacent M T turn true _ 0).mp
    apply Or.inl
    congr 1
    exact (by decide +kernel : ∀ turn : Column, turn = rootColumn turn true 0+15) turn

end FourColor.PortedSphereOpen

namespace FourColor.RootedGraphTree

open SimpleGraph
variable {V : Type*} (G : SimpleGraph V) (connected : G.Connected) (root : V)

include connected in
theorem lower_neighbour (v : V) (different : v ≠ root) :
    ∃ w, G.Adj v w ∧ G.dist w root < G.dist v root := by
  obtain ⟨walk,length⟩ := connected.exists_walk_length_eq_dist v root
  cases walk with
  | nil => exact (different rfl).elim
  | @cons v w root edge walk =>
    refine ⟨w,edge,?_⟩
    have bound := G.dist_le walk
    simp only [Walk.length_cons] at length
    omega

noncomputable def parent (v : V) : V := by
  classical
  exact if same : v = root then root else Classical.choose (lower_neighbour G connected root v same)

theorem descending (v : V) (different : v ≠ root) :
    G.Adj v (parent G connected root v) ∧
      G.dist (parent G connected root v) root < G.dist v root := by
  classical
  simpa only [parent,dite_eq_right different] using
    Classical.choose_spec (lower_neighbour G connected root v different)

end FourColor.RootedGraphTree
