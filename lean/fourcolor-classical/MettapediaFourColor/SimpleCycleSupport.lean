import Mettapedia.GraphTheory.FourColor.GoertzelV24OrbitFaceCycleSpaceEquality
import Mettapedia.GraphTheory.FourColor.VertexKirchhoff
import Mettapedia.GraphTheory.FourColor.CyclicEdgeCut

/-!
# A nonzero circulation in a simple graph has at least three edges

At each endpoint of a supported edge, Kirchhoff's law supplies another
supported edge. Those two edges are distinct: otherwise they would join
the same two endpoints as the first edge. The result is independent of
planarity and of cubicity.
-/
namespace FourColor.SimpleCycleSupport

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24PrimalCycleSpace
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

def support (chain : G.edgeSet → F2) : Finset G.edgeSet :=
  Finset.univ.filter fun e => chain e ≠ 0

theorem other_incident (chain : G.edgeSet → F2)
    (flow : ∀ v, scalarVertexKirchhoffSum G chain v = 0)
    (e : G.edgeSet) (active : chain e ≠ 0) (v : V) (incident : v ∈ e.val) :
    ∃ a ∈ support chain, a ≠ e ∧ v ∈ a.val := by
  by_contra none
  have zero (a : G.edgeSet) (member : a ∈ incidentEdgeFinset G v) (different : a ≠ e) :
      chain a = 0 := by
    by_contra nonzero
    exact none ⟨a,by simp [support,nonzero],different,by
      simpa only [incidentEdgeFinset,Finset.mem_filter,Finset.mem_univ,true_and] using member⟩
  have member : e ∈ incidentEdgeFinset G v := by simp [incidentEdgeFinset,incident]
  have sum : (∑ a ∈ incidentEdgeFinset G v, chain a) = chain e := by
    apply Finset.sum_eq_single e
    · exact zero
    · exact fun absent => (absent member).elim
  exact active (sum.symm.trans (flow v))

theorem three_le_of_flow (chain : G.edgeSet → F2)
    (flow : ∀ v, scalarVertexKirchhoffSum G chain v = 0)
    (e : G.edgeSet) (active : chain e ≠ 0) : 3 ≤ (support chain).card := by
  rcases e with ⟨e,valid⟩
  induction e using Sym2.inductionOn with
  | _ u v =>
    let edge : G.edgeSet := ⟨s(u,v),valid⟩
    have adjacent : G.Adj u v := valid
    obtain ⟨a,ha,ae,ua⟩ := other_incident chain flow edge active u (by simp [edge])
    obtain ⟨b,hb,be,vb⟩ := other_incident chain flow edge active v (by simp [edge])
    have different : a ≠ b := by
      intro equal
      apply ae
      apply Subtype.ext
      exact sym2_eq_mk_of_mem_of_mem_of_ne ua (equal.symm ▸ vb) adjacent.ne
    have subset : ({edge,a,b} : Finset G.edgeSet) ⊆ support chain := by
      intro f member
      simp only [Finset.mem_insert,Finset.mem_singleton] at member
      rcases member with rfl | rfl | rfl
      · simp [support,active,edge]
      · exact ha
      · exact hb
    have count : ({edge,a,b} : Finset G.edgeSet).card = 3 := by
      simp [ae,be,different,Ne.symm ae,Ne.symm be]
    exact count ▸ Finset.card_le_card subset

theorem three_le_of_cycleSpace (chain : G.edgeSet → F2)
    (cycle : chain ∈ f2CycleSpace G) (e : G.edgeSet) (active : chain e ≠ 0) :
    3 ≤ (support chain).card := by
  apply three_le_of_flow chain ?_ e active
  intro v
  have zero := congrFun (LinearMap.mem_ker.mp cycle) v
  change (∑ a : G.edgeSet, (if v ∈ a.val then (1 : F2) else 0)*chain a) = 0 at zero
  simpa only [scalarVertexKirchhoffSum,incidentEdgeFinset,Finset.sum_filter,
    ite_mul,one_mul,zero_mul] using zero

end
end FourColor.SimpleCycleSupport
