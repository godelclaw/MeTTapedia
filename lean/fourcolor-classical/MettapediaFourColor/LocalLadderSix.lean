import Mettapedia.GraphTheory.FourColor.ExactSizedCyclicEdgeCut
import MettapediaFourColor.LocalLadderMap
import MettapediaFourColor.LocalLadderBlank

/-! Internal six-connectivity of the ladder tubes -/
namespace FourColor.Augment.Local.Ladder
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
variable {k : ℕ}

attribute [local instance] Classical.propDecidable

theorem shore (P : V k → Prop) (E : Finset (graph k).edgeSet)
    (cut : ∀ e, e ∈ E ↔ EdgeCrossesVertexSide (graph k) P e) (l : E.card ≤ 5) :
    let small := fun A : Finset (V k) => A.card ≤ 5 ∧ (E.card ≤ 4 → A.card ≤ 2)
    small (Finset.univ.filter P) ∨ small (Finset.univ.filter (fun i => ¬P i)) := by
  let S := Finset.univ.filter P
  let C := E.image Subtype.val
  have q {x y : V k} (u : P x) (v : ¬P y) (e : (graph k).Adj x y) : s(x,y) ∈ C :=
    Finset.mem_image.mpr ⟨⟨s(x,y),e⟩,(cut _).mpr ⟨x,y,by simp,by simp,u,v⟩,rfl⟩
  have b : Border S C := by
    intro x y e
    simp only [S,Finset.mem_filter,Finset.mem_univ,true_and]
    by_cases u : P x <;> by_cases v : P y
    · exact .inl (iff_of_true u v)
    · exact .inr (q u v e)
    · exact .inr (by rw [Sym2.eq_swap]; exact q v u e.symm)
    exact .inl (iff_of_false u v)
  have z : C.card ≤ E.card := Finset.card_image_le
  have h := z.trans l
  obtain ⟨i,f,u|u⟩ := b.blank h
  · have t := b.bound f u h
    exact .inl ⟨t.1,fun v => t.2.1 (z.trans v)⟩
  have t := b.flip.bound f u h
  have r : Sᶜ = Finset.univ.filter (fun i => ¬P i) := by ext; simp [S]
  rw [r] at t
  exact .inr ⟨t.1,fun v => t.2.1 (z.trans v)⟩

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

/-- The two clauses of CubicDualInternallySixConnected on this graph. -/
theorem six (k : ℕ) :
    CyclicallyFiveEdgeConnected (graph k) ∧
      ∀ cut : ExactSizedCyclicEdgeCut (graph k) 5,
        (exactCutVertexSide cut).card ≤ 5 ∨ (exactCutVertexSide cut.compl).card ≤ 5 := by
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
end FourColor.Augment.Local.Ladder
