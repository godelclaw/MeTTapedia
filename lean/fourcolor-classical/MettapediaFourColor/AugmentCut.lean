import MettapediaFourColor.AugmentState
import MettapediaFourColor.LocalPairComplement
import MettapediaFourColor.LocalThreeMatchings
import Mettapedia.GraphTheory.FourColor.CDLFlow
import Mettapedia.GraphTheory.FourColor.Goal
import Mathlib.Tactic.FinCases

/-!
# Partial matchings with a bipartite remainder

The matched edges need no sign condition. A maximum cut supplies a first
state on every subcubic graph. The rank counts actual unmatched vertices.
At rank zero, the same Hall bound used at rank two gives the second
matching. The remaining edges form the third colour class.
-/
namespace FourColor.Augment

open SimpleGraph Mettapedia.GraphTheory.FourColor

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V : Type} {G M : SimpleGraph V}

variable [Fintype V]

private def cost (G : SimpleGraph V) (q : V → F2) (u v : V) : ℤ :=
  if G.Adj u v ∧ q u = q v then 1 else 0

def score (G : SimpleGraph V) (q : V → F2) := ∑ u, ∑ v, cost G q u v

private theorem update (x : V) (p q : V → F2)
    (same : ∀ t, t ≠ x → p t = q t) :
    score G p - score G q =
      2 * ∑ v, (cost G p x v - cost G q x v) := by
  let d := fun u v => cost G p u v - cost G q u v
  have split (u v : V) :
      cost G p u v - cost G q u v =
        (if u = x then d x v else 0) + (if v = x then d x u else 0) := by
    by_cases h : u = x
    · subst u
      by_cases k : v = x
      · subst v
        simp [cost,d]
      simp [k,d]
    by_cases k : v = x
    · subst v
      simp [h,d,cost,adj_comm (u := u) (v := x),eq_comm (a := p u),eq_comm (a := q u)]
    simp [h,k,cost,same u h,same v k]
  unfold score
  rw [← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib,split,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun u v => if u = x then d x v else 0)]
  simp [d,two_mul,show cost G p x x = 0 by simp [cost],show cost G q x x = 0 by simp [cost]]

theorem start (G : SimpleGraph V)
    (bound : ∀ v, G.degree v ≤ 3) :
    ∃ p, State G (Layer.horizontal G p) p ∧ ∀ q, score G p ≤ score G q := by
  classical
  obtain ⟨p,_,best⟩ := Finset.exists_min_image Finset.univ (score G) Finset.univ_nonempty
  refine ⟨p,⟨fun _ _ h => h.1, ?_, fun _ _ e h k => h ⟨e,k⟩⟩,fun q => best q (Finset.mem_univ _)⟩
  intro x y z hy hz
  by_contra ne
  let q := fun v => if v = x then p v + 1 else p v
  have opt := best q (Finset.mem_univ _)
  have change := update (G := G) x p q (fun t h => by simp [q,h])
  have count : ∑ v, cost G p x v + ∑ v, cost G q x v = (G.degree x : ℤ) := by
    rw [← Finset.sum_add_distrib]
    have eq (v : V) : cost G p x v + cost G q x v = if G.Adj x v then 1 else 0 := by
      by_cases e : G.Adj x v
      · have bits : ∀ a b : F2, (if a = b then (1:ℤ) else 0) +
            (if a + 1 = b then 1 else 0) = 1 := by decide +kernel
        simpa [cost,e,q,e.ne.symm] using bits (p x) (p v)
      simp [cost,e]
    simp_rw [eq]
    rw [← Finset.sum_filter, ← G.card_neighborFinset_eq_degree]
    have f : Finset.univ.filter (G.Adj x) = G.neighborFinset x := by ext; simp
    rw [f]
    simp
  have subset : ({y,z} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
  have low := Finset.sum_le_sum_of_subset_of_nonneg (f := cost G p x) subset
    (by intro i _ _; unfold cost; split <;> omega)
  rw [Finset.sum_pair ne, show cost G p x y = 1 by simp [cost,hy.1,show p y = p x from hy.2.symm],
    show cost G p x z = 1 by simp [cost,hz.1,show p z = p x from hz.2.symm]] at low
  rw [Finset.sum_sub_distrib] at change
  have b := bound x
  omega

theorem terminal [DecidableEq V] [DecidableRel G.Adj] {q : V → F2}
    (cubic : HasCubicIncidentEdgeTriples G) (s : State G M q)
    (done : ∀ v, ¬ Free M v) : TaitColorable G := by
  have hit : ∀ v, ∃ w, M.Adj v w := fun v => Classical.byContradiction
    fun h => done v fun w e => h ⟨w,e⟩
  classical
  have degree (i : V) : G.degree i = 3 :=
    (incidentEdgeFinset_card_eq_degree i).symm.trans
      (incidentEdgeFinset_card_eq_three_of_hasCubicIncidentEdgeTriples cubic i)
  obtain ⟨B,b⟩ := Local.complementary_of_cap degree s (by
    intro a
    have e : Finset.univ.filter (Free M) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun i h => done i (Finset.mem_filter.mp h).2
    simp [e])
  let K := (G \ M) \ B
  have third : PairingChange G K := by
    refine ⟨fun _ _ e => e.1.1,?_⟩
    intro i j k ij ik
    obtain ⟨u,hu⟩ := hit i
    obtain ⟨v,hv⟩ := b.hit i
    have uv : u ≠ v := fun e => (b.sub hv).2 (e ▸ hu)
    have uj : u ≠ j := fun e => ij.1.2 (e ▸ hu)
    have vj : v ≠ j := fun e => ij.2 (e ▸ hv)
    have sub : ({u,v,j} : Finset V) ⊆ G.neighborFinset i := by
      simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff,mem_neighborFinset]
      exact ⟨s.sub hu,(b.sub hv).1,ij.1.1⟩
    have eq := Finset.eq_of_subset_of_card_le sub (by
      rw [card_neighborFinset_eq_degree,degree,Finset.card_insert_of_notMem
        (by simp [uv,uj]),Finset.card_pair vj])
    have m := (G.mem_neighborFinset i k).mpr ik.1.1
    rw [← eq,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at m
    exact ((m.resolve_left (fun e => ik.1.2 (e.symm ▸ hu))).resolve_left
      (fun e => ik.2 (e.symm ▸ hv))).symm
  apply Local.colour_of_three (G := G) ![M,B,K]
  · intro i
    fin_cases i
    · exact ⟨s.sub,s.unique⟩
    · exact ⟨b.sub.trans sdiff_le,b.unique⟩
    exact third
  intro i j e
  by_cases a : M.Adj i j
  · exact ⟨0,a⟩
  by_cases c : B.Adj i j
  · exact ⟨1,c⟩
  exact ⟨2,⟨e,a⟩,c⟩

end
end FourColor.Augment
