import MettapediaFourColor.PortedSphereFaces

/-!
# Spherical geometry of a filled six-frontier mesh

The core descending tree and the six disk trees supply connectedness.
Every face is triangular by local rotation transport. The mesh Euler
budget and the six disk budgets then give a genuine spherical rotation.
No colouring or minimal-counterexample premise is used.
-/

namespace FourColor.PortedSphereAssembly

open SimpleGraph AnnularCapData PortedSphereData
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap
set_option backward.isDefEq.respectTransparency false

variable (M : PortedSphereData.Certified) (T : Port → CapData)

def parent : Vertex M T → Vertex M T
  | .inl u => .inl (M.parent u)
  | .inr ⟨p,v⟩ => if v = (T p).gate then .inl (M.ring p 0)
      else child M T p ((T p).parent v)
def rank : Vertex M T → ℕ
  | .inl u => M.rank u
  | .inr ⟨p,v⟩ => M.rankBound+1+(T p).rank v

theorem descending (v : Vertex M T) (different : v ≠ .inl M.root) :
    (graph M T).Adj v (parent M T v) ∧ rank M T (parent M T v) < rank M T v := by
  rcases v with u | ⟨p,v⟩
  · exact M.tree u (fun same => different (congrArg Sum.inl same))
  · by_cases at_gate : v = (T p).gate
    · subst v
      refine ⟨?_,?_⟩
      · have crosses : (graph M T).Adj (child M T p (T p).gate) (.inl (M.ring p 0)) :=
          ⟨0,rfl,(T p).gateAttached false⟩
        simpa [parent,child] using crosses
      · have bound := M.rankSmall (M.ring p 0)
        simpa only [parent,rank,ite_true] using
          (show M.rank (M.ring p 0) < M.rankBound+1+(T p).rank (T p).gate by omega)
    · have step := (T p).tree v at_gate
      constructor
      · simpa [parent,at_gate,child,graph,adjacent] using step.1
      · change rank M T (if v = (T p).gate then .inl (M.ring p 0)
          else child M T p ((T p).parent v)) < _
        rw [if_neg at_gate]
        change M.rankBound+1+(T p).rank ((T p).parent v) < M.rankBound+1+(T p).rank v
        omega

theorem connected : (graph M T).Connected :=
  RankedGraphConnectivity.connected _ (.inl M.root) (parent M T) (rank M T)
    (descending M T)

def outer : (graph M T).Dart :=
  ⟨(.inl (M.ring 0 0),.inl (M.ring 0 1)),(M.boundaryEdges 0 0).2⟩
def rotation : SimpleGraphDartRotation.Data (graph M T) := (rows M T).rotation (outer M T)

theorem cyclic : (rotation M T).IsVertexwiseCyclic := (rows M T).cyclic (outer M T)
theorem triangular : Triangular (rotation M T) := by
  intro d
  apply Dart.ext
  exact face_cube M T d.fst d.snd d.adj

theorem vertex_count : Fintype.card (Vertex M T) = M.size+∑ p, (T p).size := by
  simp only [Vertex,CapVertex,Core,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin]

theorem cap_balance : (∑ p, ∑ v, ((T p).template false v).length)+36 =
    6*∑ p, (T p).size := by
  have combined : (∑ p : Port, ((∑ v, ((T p).template false v).length)+6)) =
      ∑ p : Port, 6*(T p).size :=
    Finset.sum_congr rfl (fun p _ => (T p).lengthBalance false)
  simpa only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Port,Fintype.card_fin,nsmul_eq_mul,Finset.mul_sum,Nat.cast_id,Nat.reduceMul] using combined

theorem dart_balance : Nat.card (graph M T).Dart+12 = 6*Fintype.card (Vertex M T) := by
  rw [(rows M T).dart_count,vertex_count]
  simp only [rows,star,List.length_map,Fintype.sum_sum_type,Fintype.sum_sigma]
  have mesh := M.balance
  have caps := cap_balance T
  omega

theorem sphere : SphericalSixStarSupply.Sphere (graph M T) (rotation M T) := by
  apply TriangularRotationSphere.of_dart_count (rotation M T)
    (triangular M T) (connected M T) (cyclic M T)
  simpa only [Nat.card_eq_fintype_card] using dart_balance M T

end FourColor.PortedSphereAssembly
