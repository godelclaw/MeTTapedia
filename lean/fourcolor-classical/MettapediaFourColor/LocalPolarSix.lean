import MettapediaFourColor.LocalPolarMiddle

/-! Internal six-connectivity for tubes of at least thirteen rows -/
namespace FourColor.Augment.Local.Polar
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
variable {n : ℕ}

theorem connected (a : 12 ≤ n) : (graph n).Connected := by
  classical
  constructor
  intro u v
  by_contra neg
  let S := Finset.univ.filter ((graph n).Reachable u)
  have cut : Border S ∅ := by
    intro x y e
    left
    simp only [S,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨fun h => h.trans e.reachable,fun h => h.trans e.symm.reachable⟩
  have large {A : Finset (V n)} {x : V n} (p : Border A ∅) (h : x ∈ A)
      {i : ℕ} (f : i ≤ n) (m : Blank A false i) : False :=
    (Finset.card_pos.mpr ⟨x,h⟩).ne' ((p.bound f m (by simp)).2.2 (by simp))
  obtain ⟨i,f,b|b⟩ := cut.blank a (by simp)
  · exact large cut (Finset.mem_filter.mpr ⟨Finset.mem_univ _,.rfl⟩) f b
  exact large cut.flip (x := v) (by simp [S,neg]) f b

attribute [local instance] Classical.propDecidable

theorem shore (a : 12 ≤ n) (P : V n → Prop) (E : Finset (graph n).edgeSet)
    (cut : ∀ e, e ∈ E ↔ EdgeCrossesVertexSide (graph n) P e) (l : E.card ≤ 5) :
    let small := fun A : Finset (V n) => A.card ≤ 5 ∧ (E.card ≤ 4 → A.card ≤ 2)
    small (Finset.univ.filter P) ∨ small (Finset.univ.filter (fun i => ¬P i)) := by
  let S := Finset.univ.filter P
  let C := E.image Subtype.val
  have q {x y : V n} (u : P x) (v : ¬P y) (e : (graph n).Adj x y) : s(x,y) ∈ C :=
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
  obtain ⟨i,f,u|u⟩ := b.blank a h
  · have t := b.bound f u h
    exact .inl ⟨t.1,fun v => t.2.1 (z.trans v)⟩
  have t := b.flip.bound f u h
  have r : Sᶜ = Finset.univ.filter (fun i => ¬P i) := by ext; simp [S]
  rw [r] at t
  exact .inr ⟨t.1,fun v => t.2.1 (z.trans v)⟩

theorem three (P : V n → Prop) (h : HasCycleOnSide (graph n) P) :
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

theorem six (a : 12 ≤ n) : CubicDualInternallySixConnected (graph n) := by
  constructor
  · apply cyclicallyFiveEdgeConnected_iff_noCyclicEdgeCutOfSizeAtMostFour.mpr
    rintro ⟨cut,l⟩
    rcases shore a _ _ cut.hcut_eq (l.trans (by decide)) with a|a
    · exact (three _ cut.hinside_cycle).not_gt (Nat.lt_succ_iff.mpr (a.2 l))
    have e : Finset.univ.filter (fun v => ¬ cut.side v) = Finset.univ.filter cut.compl.side := by
      ext; simp [SmallCyclicEdgeCut.compl]
    have y := a.2 l
    rw [e] at y
    exact (three _ cut.compl.hinside_cycle).not_gt (Nat.lt_succ_iff.mpr y)
  intro cut
  rcases shore a _ _ cut.hcut_eq cut.hcard_eq.le with a|a
  · exact .inl a.1
  have e : Finset.univ.filter (fun v => ¬ cut.side v) = exactCutVertexSide cut.compl := by
    ext; simp [ExactSizedCyclicEdgeCut.compl]
  exact .inr (e ▸ a.1)

end
end FourColor.Augment.Local.Polar
