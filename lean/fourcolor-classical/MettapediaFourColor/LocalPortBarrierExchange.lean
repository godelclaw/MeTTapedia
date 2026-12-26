import MettapediaFourColor.LocalPortBarrierLeaves

/-!
# Exchanging exposed pairs

If the outside alone cannot be matched, any two disjoint matchable
pairs admit a cross pair incident to either specified vertex of the
first pair. The switched component supplies its entire matching.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Barrier
open SimpleGraph Bridge
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} [DecidableEq V] {K M N : SimpleGraph V} {A B C S W : Finset V}
  {x y i j k l : V}


def Bare (K : SimpleGraph V) (W : Finset V) :=
  ∃ M, OutsidePair K M W

def Allows (K : SimpleGraph V) (W : Finset V) (i j : V) :=
  ∃ M, OutsidePair K M (W \ {i,j})

theorem Allows.rev (p : Allows K W i j) : Allows K W j i := by
  rwa [Allows,Finset.pair_comm]

variable [Finite V]
attribute [local instance 2100] Subtype.fintype

theorem exchange (no : ¬ Bare K W)
    (mi : i ∈ W) (mj : j ∈ W) (mk : k ∈ W) (ml : l ∈ W)
    (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l)
    (p : Allows K W i j) (q : Allows K W k l) :
    Allows K W j k ∨ Allows K W j l := by
  let : Fintype V := Fintype.ofFinite V
  obtain ⟨M,a⟩ := p
  obtain ⟨N,b⟩ := q
  have li := leaf_left a b (i := i) (by simp) (by simp [mi,ik,il])
  have lj := leaf_left a b (i := j) (by simp) (by simp [mj,jk,jl])
  have lk := leaf_right a b (i := k) (by simp [mk,ik.symm,jk.symm]) (by simp)
  have ll := leaf_right a b (i := l) (by simp [ml,il.symm,jl.symm]) (by simp)
  let P := (diff M N).Reachable i
  have pi : P i := .rfl
  have closed : Bridge.Closed M N P := Bridge.component M N i
  obtain ⟨t,⟨ti,dt,pt⟩,uniq⟩ := Cap.other_leaf (change_cap a b) li
  have key := leaf_source a b dt
  have options : t = j ∨ t = k ∨ t = l := by
    simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton] at key
    tauto
  have pj : P j ↔ j = t := ⟨fun h => uniq j ⟨ij.symm,lj,h⟩,fun h => h.symm ▸ pt⟩
  have pk : P k ↔ k = t := ⟨fun h => uniq k ⟨ik.symm,lk,h⟩,fun h => h.symm ▸ pt⟩
  have pl : P l ↔ l = t := ⟨fun h => uniq l ⟨il.symm,ll,h⟩,fun h => h.symm ▸ pt⟩
  have same (v : V) (a : v ≠ i) (b : v ≠ j) (c : v ≠ k) (d : v ≠ l) :
      @ite Prop (P v) (Classical.propDecidable _) (v ∈ W \ {k,l}) (v ∈ W \ {i,j}) ↔ v ∈ W := by
    simp [a,b,c,d]
  rcases options with rfl|rfl|rfl
  · exfalso
    refine no ⟨_,a.combine b closed ?_⟩
    intro v
    by_cases vi : v = i
    · simp [vi,pi,ik,il]
    by_cases vj : v = t
    · simp [vj,pj,jk,jl]
    by_cases vk : v = k
    · simp [vk,pk,jk.symm,ik.symm]
    by_cases vl : v = l
    · simp [vl,pl,jl.symm,il.symm]
    exact (same v vi vj vk vl).symm
  · left
    refine ⟨_,a.combine b closed ?_⟩
    intro v
    by_cases vi : v = i
    · simp [vi,pi,ij,ik,il]
    by_cases vj : v = j
    · simp [vj,pj,jk]
    by_cases vk : v = t
    · simp [vk,pk]
    by_cases vl : v = l
    · simp [vl,pl,kl.symm,il.symm,jl.symm]
    rw [same v vi vj vk vl]
    simp [vj,vk]
  right
  refine ⟨_,a.combine b closed ?_⟩
  intro v
  by_cases vi : v = i
  · simp [vi,pi,ij,ik,il]
  by_cases vj : v = j
  · simp [vj,pj,jl]
  by_cases vk : v = k
  · simp [vk,pk,kl,ik.symm,jk.symm]
  by_cases vl : v = t
  · simp [vl,pl]
  rw [same v vi vj vk vl]
  simp [vj,vl]

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Barrier
