import MettapediaFourColor.LocalPortPipeGraph

/-!
# Reading the original edges without multiplicities
-/
namespace FourColor.Augment.Local.Port.Pipe
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

set_option synthInstance.maxSize 4096
variable {n : ℕ}

def weight (k : Index n) : ℕ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (Sum.elim (fun _ => 2)
  (Sum.elim (fun p => 2*p.1.val + 3) (Sum.elim (fun p => 2*p.1.val + 4)
  (Sum.elim (fun p => 2*p.1.val + 4) (fun _ => 2*n + 4)))))) k

theorem weight_eq (k : Index n) :
    weight k = level ((ends n).get k).1 + level ((ends n).get k).2 := by
  rcases k with i|i|i|⟨j,i⟩|⟨j,i⟩|⟨j,i⟩|i
  all_goals
    simp only [weight,ends,Rows.get,Sum.elim_inr,Sum.elim_inl,Function.uncurry_apply_pair,
      level_lo,level_hi]
    first | omega | simp [level,P,T,D,U,Q]
  all_goals omega

theorem separate (k : Index n) : name k ≠ gap n := by
  intro h
  have t : weight k = 1 := by
    rw [weight_eq]
    rcases Sym2.eq_iff.mp h with ⟨x,y⟩|⟨x,y⟩ <;> rw [x,y] <;> rfl
  rcases k with i|i|i|⟨j,i⟩|⟨j,i⟩|⟨j,i⟩|i
  all_goals simp [weight] at t
  simp [name,Rows.get,ends,gap,P,T] at h

theorem wire_inj (j k : Fin (n + 1)) (i r : Column)
    (h : s(lo j i, hi j i) = s(lo k r, hi k r)) : j = k ∧ i = r := by
  rcases Sym2.eq_iff.mp h with ⟨x,_⟩|⟨x,y⟩
  · have t := congrArg level x
    rw [level_lo,level_lo] at t
    have e : j = k := by omega
    subst k
    exact ⟨rfl,lo_inj j x⟩
  have t := congrArg level x
  have u := congrArg level y
  rw [level_lo,level_hi] at t
  rw [level_hi,level_lo] at u
  omega

theorem name_inj : Function.Injective (@name n) := by
  intro k l h
  have w : weight k = weight l := by
    rw [weight_eq,weight_eq]
    rcases Sym2.eq_iff.mp h with ⟨x,y⟩|⟨x,y⟩
    · rw [x,y]
    rw [x,y,add_comm]
  rcases k with i|i|i|⟨j,i⟩|⟨j,i⟩|⟨j,i⟩|i <;>
    rcases l with r|r|r|⟨k,r⟩|⟨k,r⟩|⟨k,r⟩|r
  all_goals simp only [weight,Sum.elim_inl,Sum.elim_inr] at w
  all_goals try omega
  all_goals first
    | obtain ⟨rfl,rfl⟩ := wire_inj j k i r h; rfl
    | simp only [name,ends,Rows.get,P,T,U,D,Q,Sym2.eq_iff,
        Sum.elim_inr,Sum.elim_inl,Function.uncurry_apply_pair,
        Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq,reduceCtorEq,
        or_false,false_or,and_false,Fin.succ_inj] at h ⊢
  all_goals first
    | exact h.1
    | revert i r; decide +kernel
    | obtain ⟨⟨_,e⟩,_,d⟩ := h; simp_all

theorem edge (k : Index n) : name k ∈ (graph n).edgeSet :=
  ⟨ends_ne k,.inr ⟨k,rfl⟩⟩

theorem cut (n : ℕ) : (graph n).Adj (P 0) (T 0) :=
  ⟨by simp [P,T],.inl rfl⟩

theorem graph_edges (n : ℕ) : (graph n).edgeFinset =
    insert (gap n) (Finset.univ.image name) := by
  ext ⟨⟨u,v⟩⟩
  rw [mem_edgeFinset]
  change ((graph n).Adj u v) ↔ s(u,v) ∈ _
  simp only [Finset.mem_insert,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · exact fun h => h.2
  rintro (e|⟨k,e⟩)
  · change s(u,v) ∈ (graph n).edgeSet
    rw [e]
    exact cut n
  change s(u,v) ∈ (graph n).edgeSet
  rw [← e]
  exact edge k

end
end FourColor.Augment.Local.Port.Pipe
