import MettapediaFourColor.LocalCrownShore
import Mettapedia.GraphTheory.FourColor.CubicDualInternalSixConnectivity

/-! # The short-cut bound on the actual joined graph -/
namespace FourColor.Augment.Local.Crown
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {I : Type} {σ : Equiv.Perm I}

def tip (σ : Equiv.Perm I) (v : I × X) (j : Fin 3) : I × X :=
  (jump σ v.2 (port v.2 j) v.1,port v.2 j)

theorem port_inj : ∀ x j k, port x j = port x k → j = k := by decide +kernel

theorem tip_inj (v : I × X) : Function.Injective (tip σ v) :=
  fun _ _ h => port_inj _ _ _ (congrArg Prod.snd h)

theorem tip_edge (v : I × X) (j : Fin 3) : (graph σ).Adj v (tip σ v j) := by
  refine ⟨?_,rfl⟩
  exact (show ∀ x j, near x (port x j) by decide +kernel) v.2 j

theorem tips {u v : I × X} (h : (graph σ).Adj u v) : ∃ j, tip σ u j = v := by
  obtain ⟨j,e⟩ := seen _ _ h.1
  exact ⟨j,Prod.ext (by change jump σ u.2 (port u.2 j) u.1 = v.1; rw [e]; exact h.2) e⟩

variable [Fintype I]

theorem cubic (σ : Equiv.Perm I) (v : I × X) : (graph σ).degree v = 3 := by
  have e : (graph σ).neighborFinset v = Finset.univ.image (tip σ v) := by
    ext x
    rw [mem_neighborFinset]
    constructor
    · intro h
      obtain ⟨j,rfl⟩ := tips h
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · intro h
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
      exact tip_edge _ _
  rw [← card_neighborFinset_eq_degree,e,Finset.card_image_of_injective _ (tip_inj v),
    Finset.card_fin]

omit [Fintype I] in
theorem connected [Finite I] [Nonempty I] (cy : Cyclic σ) : (graph σ).Connected := by
  let inst := Fintype.ofFinite I
  constructor
  intro u v
  by_contra n
  let S := Finset.univ.filter ((graph σ).Reachable u)
  have cut : Rim σ S ∅ :=
    fun _ _ a b e => (b (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(Finset.mem_filter.mp a).2.trans e.reachable⟩)).elim
  have large (T : Finset (I × X)) (t : Rim σ T ∅) (x : I × X) (h : x ∈ T) : 3 ≤ T.card := by
    have le : (graph σ).neighborFinset x ⊆ T := by
      intro y a
      by_contra b
      exact Finset.notMem_empty _ (t h b (((graph σ).mem_neighborFinset _ _).mp a))
    simpa only [card_neighborFinset_eq_degree,cubic] using Finset.card_le_card le
  rcases shore cy cut (by simp) with b|b
  · have := large _ cut u (Finset.mem_filter.mpr ⟨Finset.mem_univ _,.rfl⟩)
    exact (b.2 (by simp)).not_gt this
  have := large _ cut.flip v (by simp [S,n])
  exact (b.2 (by simp)).not_gt this

theorem tiny (cy : Cyclic σ) (P : (I × X) → Prop) (E : Finset (graph σ).edgeSet)
    (cut : ∀ e, e ∈ E ↔ EdgeCrossesVertexSide (graph σ) P e) (l : E.card ≤ 5) :
    let small := fun A : Finset ((I × X)) => A.card ≤ 5 ∧ (E.card ≤ 4 → A.card ≤ 2)
    small (Finset.univ.filter P) ∨ small (Finset.univ.filter (fun i => ¬P i)) := by
  let S := Finset.univ.filter P
  let C := E.image Subtype.val
  have b : Rim σ S C := by
    intro x y u v a
    have e : P x := (Finset.mem_filter.mp u).2
    have f : ¬P y := fun z => v (Finset.mem_filter.mpr ⟨Finset.mem_univ _,z⟩)
    exact Finset.mem_image.mpr ⟨⟨s(x,y),a⟩,(cut _).mpr ⟨x,y,by simp,by simp,e,f⟩,rfl⟩
  have z : C.card ≤ E.card := Finset.card_image_le
  have h := z.trans l
  rcases shore cy b h with u|u
  · have t := u
    exact .inl ⟨t.1,fun v => t.2 (z.trans v)⟩
  have t := u
  have a : Sᶜ = Finset.univ.filter (fun i => ¬P i) := by ext; simp [S]
  rw [a] at t
  exact .inr ⟨t.1,fun v => t.2 (z.trans v)⟩


theorem three (P : (I × X) → Prop) (h : HasCycleOnSide (graph σ) P) :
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

theorem six (cy : Cyclic σ) : CubicDualInternallySixConnected (graph σ) := by
  constructor
  · apply cyclicallyFiveEdgeConnected_iff_noCyclicEdgeCutOfSizeAtMostFour.mpr
    rintro ⟨cut,l⟩
    rcases tiny cy _ _ cut.hcut_eq (l.trans (by decide)) with a|a
    · exact (three _ cut.hinside_cycle).not_gt (Nat.lt_succ_iff.mpr (a.2 l))
    have e : Finset.univ.filter (fun v => ¬ cut.side v) = Finset.univ.filter cut.compl.side := by
      ext; simp [SmallCyclicEdgeCut.compl]
    have y := a.2 l
    rw [e] at y
    exact (three _ cut.compl.hinside_cycle).not_gt (Nat.lt_succ_iff.mpr y)
  intro cut
  rcases tiny cy _ _ cut.hcut_eq cut.hcard_eq.le with a|a
  · exact .inl a.1
  have e : Finset.univ.filter (fun v => ¬ cut.side v) = exactCutVertexSide cut.compl := by
    ext; simp [ExactSizedCyclicEdgeCut.compl]
  exact .inr (e ▸ a.1)

end
end FourColor.Augment.Local.Crown
