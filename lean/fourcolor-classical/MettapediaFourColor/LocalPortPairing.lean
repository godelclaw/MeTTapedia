import MettapediaFourColor.LocalPortLock
import MettapediaFourColor.LocalCapLeaves

/-!
# Where an active path can end

Deleting the two marked vertices leaves degree at most two in each
active graph. An active arm has degree one there, since girth excludes
an interior vertex incident to two ports. Thus a path which pairs the
two left arms cannot also touch a right arm.
-/
namespace FourColor.Augment.Local.Port
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {x y u v w i j : V} {f h : Sym2 V → Ink} {a : Ink}

set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 8
theorem Opened.hit (o : Opened G x y f) (g : Geometry G)
    (hi : Interior x y i) (z : a ≠ 0) : ∃ j, G.Adj i j ∧ f s(i,j) = a := by
  classical
  obtain ⟨j,k,l,jk,jl,kl,t⟩ := Finset.card_eq_three.mp
    ((G.card_neighborFinset_eq_degree i).trans
      ((degree_instance_independent i _ _).trans (g.cubic i)))
  have m (b) : G.Adj i b ↔ b ∈ ({j,k,l} : Finset V) := by rw [← mem_neighborFinset,t]
  have ij := (m j).mpr (by simp)
  have ik := (m k).mpr (by simp)
  have il := (m l).mpr (by simp)
  have test : ∀ a b c d : Ink, a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 → b + (c+d) = 0 →
      b = a ∨ c = a ∨ d = a := by decide +kernel
  rcases test a _ _ _ z (o.live hi ij) (o.live hi ik) (o.live hi il)
      (o.sum i hi j k l ij ik il jk jl kl) with r|r|r
  · exact ⟨_,ij,r⟩
  · exact ⟨_,ik,r⟩
  exact ⟨_,il,r⟩

attribute [local instance] Classical.propDecidable
attribute [local instance 2100] Subtype.fintype

theorem Opened.cap (o : Opened G x y f) (g : Geometry G) (z : a ≠ 0) (i : V) :
    (strand G x y f a).degree i ≤ 2 := by
  classical
  let A := strand G x y f a
  have sub : A.neighborFinset i ⊆ G.neighborFinset i :=
    fun _ e => (G.mem_neighborFinset _ _).mpr ((A.mem_neighborFinset _ _).mp e).2.2.1
  by_cases hi : Interior x y i
  · obtain ⟨j,ij,t⟩ := o.hit g hi z
    have lt : A.neighborFinset i ⊂ G.neighborFinset i := by
      refine ⟨sub,fun h => ?_⟩
      exact ((A.mem_neighborFinset _ _).mp (h ((G.mem_neighborFinset _ _).mpr ij))).2.2.2 t
    have b := Finset.card_lt_card lt
    rw [card_neighborFinset_eq_degree,card_neighborFinset_eq_degree,
      (degree_instance_independent i _ _).trans (g.cubic i)] at b
    exact Nat.le_of_lt_succ b
  have empty : A.neighborFinset i = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun _ e => hi ((A.mem_neighborFinset _ _).mp e).1
  rw [← card_neighborFinset_eq_degree,empty]
  simp

theorem Opened.leaf (o : Opened G x y f) (g : Geometry G)
    (hi : Interior x y i) (arm : G.Adj i j) (tip : j = x ∨ j = y)
    (z : a ≠ 0) (active : f s(i, j) ≠ a) : (strand G x y f a).degree i = 1 := by
  obtain ⟨k,ik,t⟩ := o.hit g hi z
  have jk : j ≠ k := fun h => active (by rw [h,t])
  obtain ⟨l,lj,lk,list⟩ := last_neighbor g arm ik jk
  have il := (list l).mpr (.inr (.inl rfl))
  have hl : Interior x y l := by
    rcases tip with rfl|rfl
    · exact ⟨lj,fun e => g.triangle arm (e.symm ▸ o.edge) il.symm⟩
    exact ⟨fun e => g.triangle arm (e.symm ▸ o.edge.symm) il.symm,lj⟩
  apply degree_eq_one_iff_existsUnique_adj.mpr
  refine ⟨l,⟨hi,hl,il,(o.proper g hi il ik lk).trans_eq t⟩,?_⟩
  intro b e
  have ep : (strand G x y f a).Adj i b := e
  rcases (list b).mp ep.2.2.1 with rfl|rfl|rfl
  · exact (tip.elim ep.2.1.1 ep.2.1.2).elim
  · rfl
  exact (ep.2.2.2 t).elim

theorem return_disjoint (o : Opened G x y f) (g : Geometry G) (z : a ≠ 0)
    (xu : G.Adj x u) (xv : G.Adj x v) (yw : G.Adj y w)
    (yu : y ≠ u) (yv : y ≠ v) (xw : x ≠ w) (uv : u ≠ v)
    (au : f s(x, u) ≠ a) (av : f s(x, v) ≠ a) (aw : f s(y, w) ≠ a)
    (r : (strand G x y f a).Reachable u v) : ¬(strand G x y f a).Reachable u w := by
  have lu := o.leaf g ⟨xu.ne.symm,yu.symm⟩ xu.symm (.inl rfl) z (by rw [Sym2.eq_swap]; exact au)
  have lv := o.leaf g ⟨xv.ne.symm,yv.symm⟩ xv.symm (.inl rfl) z (by rw [Sym2.eq_swap]; exact av)
  have lw := o.leaf g ⟨xw.symm,yw.ne.symm⟩ yw.symm (.inr rfl) z (by rw [Sym2.eq_swap]; exact aw)
  have wu : w ≠ u := fun h => g.triangle o.edge (h ▸ yw) xu.symm
  have wv : w ≠ v := fun h => g.triangle o.edge (h ▸ yw) xv.symm
  intro t
  exact wv ((Cap.other_leaf (o.cap g z) lu).unique ⟨wu,lw,t⟩ ⟨uv.symm,lv,r⟩)

end
end FourColor.Augment.Local.Port
