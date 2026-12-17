import MettapediaFourColor.LocalEscortOffer

/-! # Keep old edges unless they conflict or use the remaining allowance -/
namespace FourColor.Augment.Local.Escort
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} {G M N A B D H : SimpleGraph V} {p q : V → F2} {x y : V}

variable [Fintype V] {d : ℕ}

theorem between (h : A ≤ B) (lo : size A ≤ d) (hi : d ≤ size B) :
    ∃ U, A ≤ U ∧ U ≤ B ∧ size U = d := by
  classical
  obtain ⟨S,u,v,r⟩ := Finset.exists_subsuperset_card_eq (edgeFinset_mono h) lo hi
  let R := B.edgeFinset \ S
  let U := B.deleteEdges (↑R)
  have e : U.edgeFinset = S := by
    ext ⟨x,y⟩
    change s(x,y) ∈ U.edgeFinset ↔ s(x,y) ∈ S
    simp only [U,mem_edgeFinset,mem_edgeSet,deleteEdges_adj,Finset.mem_coe,R,Finset.mem_sdiff]
    have w : s(x,y) ∈ S → B.Adj x y := fun m => mem_edgeFinset.mp (v m)
    tauto
  exact ⟨U,edgeFinset_subset_edgeFinset.mp (e.symm ▸ u),
    edgeFinset_subset_edgeFinset.mp (e.symm ▸ v),by rw [weight,e,r]⟩

theorem trim (h : A ≤ B) (u : size (A \ N) ≤ d) :
    ∃ Y, A ≤ Y ∧ Y ≤ B ∧ size (Y \ N) ≤ d ∧ size (B \ Y) ≤ size (B \ N) - d := by
  by_cases done : size (B \ N) ≤ d
  · exact ⟨B,h,le_rfl,done,by rw [covered le_rfl]; omega⟩
  let H := A ⊔ (B ⊓ N)
  have ab : H ≤ B := sup_le h inf_le_left
  have x : size (H \ N) ≤ d := by
    refine le_trans (mono ?_) u
    rintro i j ⟨e|e,f⟩
    · exact ⟨e,f⟩
    exact (f e.2).elim
  have y := mono (inf_le_inf_right N ab)
  have bh := divide H N
  have bb := divide B N
  obtain ⟨Y,l,r,c⟩ := between (d := size (B ⊓ N) + d) ab (by omega) (by omega)
  have g : B ⊓ Y = Y := inf_eq_right.mpr r
  have n : size (B ⊓ N) ≤ size (Y ⊓ N) := mono (le_inf (le_sup_right.trans l) inf_le_right)
  have by' := divide B Y
  rw [g] at by'
  have := divide Y N
  exact ⟨Y,le_sup_left.trans l,r,by omega,by omega⟩

theorem right_loss (m : PairingChange G M) (A : SimpleGraph V) :
    size (M \ pad A M) ≤ 2 * size (A \ M) := by
  classical
  have pick (i : V) : ∃ t, ∀ j, M.Adj i j → j = t := by
    by_cases h : Free M i
    · exact ⟨i,fun j k => (h j k).elim⟩
    obtain ⟨t,e⟩ := not_forall_not.mp h
    exact ⟨t,fun _ k => m.unique k e⟩
  choose t hit using pick
  let E := (A \ M).edgeFinset
  let D := E.biUnion Sym2.toFinset
  let F := D.image fun i => s(i,t i)
  have price : F.card ≤ 2 * size (A \ M) := by
    rw [mul_comm,weight]
    refine Finset.card_image_le.trans (Finset.card_biUnion_le.trans ?_)
    simpa [E] using Finset.sum_le_sum (s := E) (f := fun z => z.toFinset.card)
      (g := fun _ => 2) (fun i _ => by rw [Sym2.card_toFinset]; split <;> decide)
  have touch (i j k : V) (x : M.Adj i j) (y : A.Adj i k) (z : k ≠ j) :
      s(i,j) ∈ F := by
    have e : s(i,k) ∈ E := mem_edgeFinset.mpr ⟨y,fun a => z (m.unique a x)⟩
    exact Finset.mem_image.mpr ⟨i,Finset.mem_biUnion.mpr
      ⟨_,e,Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _)⟩,by rw [hit _ _ x]⟩
  rw [weight]
  refine le_trans (Finset.card_le_card ?_) price
  rintro ⟨i,j⟩ a
  have h : (M \ pad A M).Adj i j := mem_edgeFinset.mp a
  have r : Reject A i j := Classical.byContradiction fun n => h.2 (.inr ⟨h.1,n⟩)
  rcases r with ⟨k,y,z⟩|⟨k,y,z⟩
  · exact touch i j k h.1 y z
  change s(i,j) ∈ F
  rw [Sym2.eq_swap]
  exact touch j i k h.1.symm y z

end
end FourColor.Augment.Local.Escort
