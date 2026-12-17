import MettapediaFourColor.LocalStitch

/-! # Cutting and stitching at a section of bounded edge boundary -/
namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} {G M N : SimpleGraph V} {S T : Finset V} {w k : ℕ}

def join (M N : SimpleGraph V) (S : Finset V) : SimpleGraph V where
  Adj i j := M.Adj i j ∧ i ∉ S ∧ j ∉ S ∨ N.Adj i j ∧ i ∈ S ∧ j ∈ S
  symm := ⟨fun _ _ h => h.imp (fun a => ⟨a.1.symm,a.2.symm⟩) (fun a => ⟨a.1.symm,a.2.symm⟩)⟩
  loopless := ⟨fun _ h => h.elim (fun a => a.1.ne rfl) (fun a => a.1.ne rfl)⟩

theorem joined (m : PairingChange G M) (n : PairingChange G N) (S : Finset V) :
    PairingChange G (join M N S) := by
  refine ⟨fun _ _ h => h.elim (fun a => m.sub a.1) (fun a => n.sub a.1),?_⟩
  rintro i j t (a|a) (b|b)
  · exact m.unique a.1 b.1
  · exact (a.2.1 b.2.1).elim
  · exact (b.2.1 a.2.1).elim
  exact n.unique a.1 b.1

theorem joined_changes (m : PairingChange G M) (n : PairingChange G N)
    (st : S ⊆ T) (small : (T \ S).card ≤ k) :
    Edits (2*k) (join M N S) (join M N T) := by
  classical
  have pick (P : SimpleGraph V) (l : PairingChange G P) (i : V) :
      ∃ j, ∀ x, P.Adj i x → x = j := by
    by_cases h : Free P i
    · exact ⟨i,fun x a => (h x a).elim⟩
    obtain ⟨j,a⟩ := not_forall_not.mp h
    exact ⟨j,fun _ e => l.unique e a⟩
  choose u hu using pick M m
  choose v hv using pick N n
  let D := T \ S
  refine ⟨D.image (fun i => s(i,u i)) ∪ D.image (fun i => s(i,v i)),?_,?_⟩
  · exact (Finset.card_union_le _ _).trans ((Nat.add_le_add (Finset.card_image_le.trans small)
      (Finset.card_image_le.trans small)).trans (by omega))
  rintro i j (⟨a|a,h⟩|⟨a|a,h⟩)
  · apply Finset.mem_union_left
    by_cases x : i ∈ T
    · exact Finset.mem_image.mpr ⟨i,Finset.mem_sdiff.mpr ⟨x,a.2.1⟩,by rw [hu i j a.1]⟩
    have y : j ∈ T := Classical.byContradiction fun y => h (.inl ⟨a.1,x,y⟩)
    exact Finset.mem_image.mpr ⟨j,Finset.mem_sdiff.mpr ⟨y,a.2.2⟩,
      by rw [hu j i a.1.symm,Sym2.eq_swap]⟩
  · exact (h (.inr ⟨a.1,st a.2.1,st a.2.2⟩)).elim
  · exact (h (.inl ⟨a.1,fun t => a.2.1 (st t),fun t => a.2.2 (st t)⟩)).elim
  apply Finset.mem_union_right
  by_cases x : i ∈ S
  · have y : j ∉ S := fun y => h (.inr ⟨a.1,x,y⟩)
    exact Finset.mem_image.mpr ⟨j,Finset.mem_sdiff.mpr ⟨a.2.2,y⟩,
      by rw [hv j i a.1.symm,Sym2.eq_swap]⟩
  exact Finset.mem_image.mpr ⟨i,Finset.mem_sdiff.mpr ⟨a.2.1,x⟩,by rw [hv i j a.1]⟩

def Seam (G : SimpleGraph V) (w : ℕ) (S : Finset V) :=
  Fits (Width w) fun i j => G.Adj i j ∧ i ∈ S ∧ j ∉ S

theorem Seam.exceptions {p q : V → F2} (h : Seam G w S) (a : State G M p) (b : State G N q) :
    ∃ E, E.card ≤ w ∧ Exceptions (join M N S) E G (fun i => if i ∈ S then q i else p i) := by
  obtain ⟨E,k,c⟩ := h
  refine ⟨E,k,?_⟩
  intro i j z
  have l := z.2
  by_cases x : i ∈ S <;> by_cases y : j ∈ S
  · exact .inl (.inr ⟨forced b ⟨z.1,by simpa [x,y] using l⟩,x,y⟩)
  · exact .inr (c i j ⟨z.1,x,y⟩)
  · exact .inr (by rw [Sym2.eq_swap]; exact c j i ⟨z.1.symm,y,x⟩)
  exact .inl (.inl ⟨forced a ⟨z.1,by simpa [x,y] using l⟩,x,y⟩)

variable [Fintype V]

def pending (M : SimpleGraph V) (S : Finset V) :=
  (Finset.univ.filter fun i => Free M i ∧ i ∉ S).card

theorem pending_anti (M : SimpleGraph V) (sub : S ⊆ T) :
    pending M T ≤ pending M S := by
  apply Finset.card_le_card
  intro i e
  have h := (Finset.mem_filter.mp e).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.1,fun t => h.2 (sub t)⟩

theorem Seam.rank_bounds (h : Seam G w S) (m : PairingChange G M) (n : Full G N) :
    pending M S ≤ rank (join M N S) ∧ rank (join M N S) ≤ pending M S + 2*w := by
  obtain ⟨E,k,c⟩ := h
  constructor
  · apply Finset.card_le_card
    intro i e
    have a := (Finset.mem_filter.mp e).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun j z =>
      z.elim (fun r => a.1 j r.1) (fun r => a.2 r.2.1)⟩
  refine (Finset.card_le_card (t :=
    (Finset.univ.filter fun i => Free M i ∧ i ∉ S) ∪ E.biUnion Sym2.toFinset) ?_).trans
    ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left ((endpoints E).trans (Nat.mul_le_mul_left 2 k)) _))
  intro i e
  have a := (Finset.mem_filter.mp e).2
  by_cases x : i ∈ S
  · obtain ⟨j,b⟩ := n.hit i
    have y : j ∉ S := fun y => a j (.inr ⟨b,x,y⟩)
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨_,c i j ⟨n.sub b,x,y⟩,Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _)⟩)
  by_cases b : Free M i
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,b,x⟩)
  obtain ⟨j,l⟩ := not_forall_not.mp b
  have y : j ∈ S := Classical.byContradiction fun y => a j (.inl ⟨l,x,y⟩)
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨_,c j i ⟨m.sub l.symm,y,x⟩,Sym2.mem_toFinset.mpr (Sym2.mem_mk_right _ _)⟩)

end
end FourColor.Augment.Local
