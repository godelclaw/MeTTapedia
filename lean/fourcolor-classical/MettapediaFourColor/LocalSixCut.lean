import MettapediaFourColor.LocalShore
import Mettapedia.GraphTheory.FourColor.CubicDualInternalSixConnectivity

/-! # The cut estimate gives cubic-dual internal six-connectivity. -/
namespace FourColor.Augment.Local.Barrel
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {k : ℕ}

theorem shore (P : V k → Prop) (E : Finset (graph k).edgeSet)
    (cut : ∀ e, e ∈ E ↔ EdgeCrossesVertexSide (graph k) P e) (l : E.card ≤ 5) :
    let small := fun A : Finset (V k) => A.card ≤ 5 ∧ (E.card ≤ 4 → A.card ≤ 2)
    small (Finset.univ.filter P) ∨ small (Finset.univ.filter (fun i => ¬P i)) := by
  let S := Finset.univ.filter P
  let C := E.image Subtype.val
  have b : Boundary S C := by
    intro x y u v a
    have e : P x := (Finset.mem_filter.mp u).2
    have f : ¬P y := fun z => v (Finset.mem_filter.mpr ⟨Finset.mem_univ _,z⟩)
    exact Finset.mem_image.mpr ⟨⟨s(x,y),a⟩,(cut _).mpr ⟨x,y,by simp,by simp,e,f⟩,rfl⟩
  have z : C.card ≤ E.card := Finset.card_image_le
  have h := z.trans l
  rcases b.partial h with u|u
  · have t := u.bound b h
    exact .inl ⟨t.1,fun v => t.2 (z.trans v)⟩
  have t := u.bound b.compl h
  have a : Sᶜ = Finset.univ.filter (fun i => ¬P i) := by ext; simp [S]
  rw [a] at t
  exact .inr ⟨t.1,fun v => t.2 (z.trans v)⟩

theorem three (P : V k → Prop) (h : HasCycleOnSide (graph k) P) :
    3 ≤ (Finset.univ.filter P).card := by
  obtain ⟨x,_,p,c,q⟩ := h
  have inj : Function.Injective (fun i : Fin p.length => p.getVert i.val) := by
    intro i j e
    exact Fin.ext (c.getVert_injOn' (Nat.le_sub_one_of_lt i.isLt)
      (Nat.le_sub_one_of_lt j.isLt) e)
  have a := Finset.card_le_card_of_injOn (s := Finset.univ) (t := Finset.univ.filter P)
    (fun i : Fin p.length => p.getVert i.val)
    (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,q _ (p.getVert_mem_support _)⟩)
    inj.injOn
  simp only [Finset.card_univ,Fintype.card_fin] at a
  exact c.three_le_length.trans a

theorem six (k : ℕ) : CubicDualInternallySixConnected (graph k) := by
  constructor
  · apply cyclicallyFiveEdgeConnected_iff_noCyclicEdgeCutOfSizeAtMostFour.mpr
    rintro ⟨cut,l⟩
    rcases shore _ _ cut.hcut_eq (l.trans (by decide)) with a|a
    · exact (three _ cut.hinside_cycle).not_gt (Nat.lt_succ_iff.mpr (a.2 l))
    have e : Finset.univ.filter (fun v => ¬ cut.side v) = Finset.univ.filter cut.compl.side := by
      ext; simp [SmallCyclicEdgeCut.compl]
    have y := a.2 l
    rw [e] at y
    exact (three _ cut.compl.hinside_cycle).not_gt (Nat.lt_succ_iff.mpr y)
  intro cut
  rcases shore _ _ cut.hcut_eq cut.hcard_eq.le with a|a
  · exact .inl a.1
  have e : Finset.univ.filter (fun v => ¬ cut.side v) = exactCutVertexSide cut.compl := by
    ext; simp [ExactSizedCyclicEdgeCut.compl]
  exact .inr (e ▸ a.1)

end
end FourColor.Augment.Local.Barrel
