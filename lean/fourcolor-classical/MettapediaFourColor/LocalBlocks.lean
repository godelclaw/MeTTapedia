import MettapediaFourColor.LocalSweep
import MettapediaFourColor.LocalMaximum

/-!
# Free vertices throughout a sweep from a maximum cut

Every matched vertex sees a free one. On an interval of a sweep the
only exceptions to this local count are endpoints of the two sections.
-/
namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] {G M : SimpleGraph V} {p : V → F2}
  {S T : Finset V} {w k : ℕ}

theorem pending_drop (M : SimpleGraph V) (st : S ⊆ T) :
    pending M S = pending M T + ((T \ S).filter (Free M)).card := by
  let A := Finset.univ.filter fun i => Free M i ∧ i ∉ S
  let B := Finset.univ.filter fun i => Free M i ∧ i ∉ T
  have b : B ⊆ A := by
    intro i h
    obtain ⟨u,f,n⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨u,f,fun x => n (st x)⟩
  have eq : A \ B = (T \ S).filter (Free M) := by
    ext i
    simp only [A,B,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_univ,true_and]
    tauto
  have h := Finset.card_sdiff_add_card_eq_card b
  rw [eq,add_comm] at h
  exact h.symm

theorem pending_step (M : SimpleGraph V) (st : S ⊆ T) (small : (T \ S).card ≤ k) :
    pending M S ≤ pending M T + k := by
  rw [pending_drop M st]
  exact Nat.add_le_add_left ((Finset.card_filter_le _ _).trans small) _

variable [DecidableRel G.Adj]

theorem Peak.block (g : Geometry G) (h : Peak G p)
    (s : Seam G w S) (t : Seam G w T) (st : S ⊆ T) :
    (T \ S).card + 4 * pending (req G p) T ≤ 4 * pending (req G p) S + 4*w := by
  classical
  let U := (T \ S).filter (Free (req G p))
  let ball := fun i => insert i (G.neighborFinset i)
  have size : (U.biUnion ball).card ≤ 4*U.card := by
    rw [mul_comm]
    refine Finset.card_biUnion_le.trans ?_
    simpa using Finset.sum_le_sum (s := U)
      (f := fun z => (ball z).card) (g := fun _ => 4)
      (fun i _ => (Finset.card_insert_le _ _).trans
        (by rw [card_neighborFinset_eq_degree,g.cubic]))
  obtain ⟨A,a,l⟩ := s
  obtain ⟨B,b,r⟩ := t
  have bound : T \ S ⊆ U.biUnion ball ∪
      (A.biUnion Sym2.toFinset ∪ B.biUnion Sym2.toFinset) := by
    intro i e
    by_cases f : Free (req G p) i
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨i,Finset.mem_filter.mpr ⟨e,f⟩,Finset.mem_insert_self _ _⟩)
    obtain ⟨u,m⟩ := not_forall_not.mp f
    obtain ⟨j,d,q⟩ := h.exit g m
    obtain ⟨it,is'⟩ := Finset.mem_sdiff.mp e
    by_cases k : j ∈ S
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨_,l j i ⟨d.symm,k,is'⟩,Sym2.mem_toFinset.mpr (Sym2.mem_mk_right _ _)⟩))
    by_cases y : j ∈ T
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨y,k⟩,q⟩,
          Finset.mem_insert_of_mem ((mem_neighborFinset _ _ _).mpr d.symm)⟩)
    exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨_,r i j ⟨d,it,y⟩,Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _)⟩))
  have card := (Finset.card_le_card bound).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add size ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (endpoints A) (endpoints B)))))
  rw [pending_drop _ st]
  change A.card ≤ w at a
  change B.card ≤ w at b
  unfold U at card
  omega

end
end FourColor.Augment.Local
