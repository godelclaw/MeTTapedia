import Mettapedia.GraphTheory.FourColor.CyclicFiveSevenPortConnectivity

/-! # Eight ports with no isolated complementary component

A cyclic shore of a cyclically five-edge-connected cubic graph has a
connected complement behind eight ports if that complement has at least
five vertices and every vertex has a neighbour within it. The two possible
components would together cost more than eight boundary edges.
-/

namespace Mettapedia.GraphTheory.FourColor.CyclicFiveEightPortConnectivity

open _root_.SimpleGraph GoertzelV24CubicSmallBoundaryCycle
open GoertzelV24CubicFourEdgeConnectedSides
noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
local instance eightConnectivityEdgeDecidableEq : DecidableEq G.edgeSet := Subtype.instDecidableEq

omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem two_le_card_of_adj (A : V → Prop) (v w : V)
    (av : A v) (aw : A w) (adjacent : G.Adj v w) : 2 ≤ Fintype.card {v // A v} := by
  let f : Fin 2 → {v // A v} := ![⟨v,av⟩,⟨w,aw⟩]
  have injective : Function.Injective f := by
    intro i j same
    fin_cases i <;> fin_cases j
    · rfl
    · exact (adjacent.ne (congrArg Subtype.val same)).elim
    · exact (adjacent.ne (congrArg Subtype.val same).symm).elim
    · rfl
  simpa using Fintype.card_le_of_injective f injective

theorem complement_connected
    (regular : G.IsRegularOfDegree 3) (cyclic : CyclicallyFiveEdgeConnected G)
    (side : V → Prop) (inside : HasCycleOnSide G side)
    (boundary : Fintype.card (CrossingSideDart G side) ≤ 8)
    (paired : ∀ v, ¬side v → ∃ w, ¬side w ∧ G.Adj v w)
    (space : 5 ≤ Fintype.card {v // ¬side v}) :
    (G.induce {v | ¬side v}).Connected := by
  let Q := fun v => ¬side v
  let H := G.induce {v | Q v}
  have positiveQ : Nonempty {v // Q v} := Fintype.card_pos_iff.mp
    (by simpa [Q] using (by omega : 0 < Fintype.card {v // ¬side v}))
  by_contra disconnected
  have notPre : ¬H.Preconnected := fun h =>
    disconnected {nonempty := positiveQ,preconnected := h}
  simp only [Preconnected,not_forall] at notPre
  obtain ⟨x,y,apart⟩ := notPre
  let c := H.connectedComponentMk x
  let A : V → Prop := fun v => ∃ hv : Q v, (⟨v,hv⟩ : {v // Q v}) ∈ c.supp
  let B : V → Prop := fun v => Q v ∧ ¬A v
  have subsetA (v : V) (h : A v) : Q v := h.choose
  have closed (v w : V) (hv : A v) (hw : Q w) (adj : G.Adj v w) : A w := by
    obtain ⟨h,hm⟩ := hv
    exact ⟨hw,c.mem_supp_of_adj_mem_supp hm adj⟩
  have xA : A x.val := ⟨x.property,ConnectedComponent.connectedComponentMk_mem⟩
  have yB : B y.val := by
    refine ⟨y.property,?_⟩
    rintro ⟨hy,hm⟩
    apply apart
    exact ConnectedComponent.exact
      (ConnectedComponent.eq_of_common_vertex hm ConnectedComponent.connectedComponentMk_mem)
  have positiveA : Nonempty {v // A v} := ⟨⟨x.val,xA⟩⟩
  have positiveB : Nonempty {v // B v} := ⟨⟨y.val,yB⟩⟩
  let fromA (d : CrossingSideDart G A) : CrossingSideDart G Q :=
    ⟨d.val,subsetA _ d.property.1,fun h =>
      d.property.2 (closed _ _ d.property.1 h d.val.adj)⟩
  let fromB (d : CrossingSideDart G B) : CrossingSideDart G Q :=
    ⟨d.val,d.property.1.1,by
      intro h
      apply d.property.2
      refine ⟨h,?_⟩
      intro ha
      exact d.property.1.2 (closed _ _ ha d.property.1.1 d.val.adj.symm)⟩
  have bound : Fintype.card (CrossingSideDart G A) +
      Fintype.card (CrossingSideDart G B) ≤ Fintype.card (CrossingSideDart G Q) := by
    have ai : Function.Injective fromA := by
      intro d e h
      apply Subtype.ext
      exact congrArg (fun z : CrossingSideDart G Q => z.val) h
    have bi : Function.Injective fromB := by
      intro d e h
      apply Subtype.ext
      exact congrArg (fun z : CrossingSideDart G Q => z.val) h
    have disjoint (d : CrossingSideDart G A) (e : CrossingSideDart G B) : fromA d ≠ fromB e := by
      intro same
      have starts := congrArg (fun z : CrossingSideDart G Q => z.val.fst) same
      exact e.property.1.2 (starts ▸ d.property.1)
    simpa only [Fintype.card_sum] using
      Fintype.card_le_of_injective (Sum.elim fromA fromB) (ai.sumElim bi disjoint)
  have total : Fintype.card {v // A v} + Fintype.card {v // B v} =
      Fintype.card {v // Q v} := by
    let partition : ({v // A v} ⊕ {v // B v}) ≃ {v // Q v} := {
      toFun := Sum.elim (fun v => ⟨v.val,subsetA _ v.property⟩)
        (fun v => ⟨v.val,v.property.1⟩)
      invFun := fun v => if h : A v.val then .inl ⟨v.val,h⟩ else .inr ⟨v.val,v.property,h⟩
      left_inv := by
        rintro (v|v)
        · change (if h : A v.val then _ else _) = _
          rw [dite_eq_left v.property]
          rfl
        · change (if h : A v.val then _ else _) = _
          rw [dite_eq_right v.property.2]
          rfl
      right_inv := by intro v; dsimp; split <;> rfl }
    simpa only [Fintype.card_sum] using Fintype.card_congr partition
  have crossingQ : Fintype.card (CrossingSideDart G Q) =
      Fintype.card (CrossingSideDart G side) := by
    rw [← card_crossingEdgeFinset_eq_card_crossingSideDart,
      ← card_crossingEdgeFinset_eq_card_crossingSideDart]
    exact congrArg Finset.card (crossingEdgeFinset_compl side)
  rw [crossingQ] at bound
  have costA := CyclicFiveSevenPortConnectivity.component_cost regular cyclic A positiveA
    (inside.mono (fun v hs ha => subsetA v ha hs))
  have costB := CyclicFiveSevenPortConnectivity.component_cost regular cyclic B positiveB
    (inside.mono (fun v hs hb => hb.1 hs))
  have cardA : 0 < Fintype.card {v // A v} := Fintype.card_pos_iff.mpr positiveA
  have cardB : 0 < Fintype.card {v // B v} := Fintype.card_pos_iff.mpr positiveB
  obtain ⟨xa,xaQ,adjA⟩ := paired x.val x.property
  obtain ⟨yb,ybQ,adjB⟩ := paired y.val y.property
  have xaA : A xa := closed _ _ xA xaQ adjA
  have ybB : B yb := ⟨ybQ,fun hyb => yB.2 (closed _ _ hyb y.property adjB.symm)⟩
  have twoA : 2 ≤ Fintype.card {v // A v} :=
    two_le_card_of_adj A x.val xa xA xaA adjA
  have twoB : 2 ≤ Fintype.card {v // B v} :=
    two_le_card_of_adj B y.val yb yB ybB adjB
  change 5 ≤ Fintype.card {v // Q v} at space
  rcases costA with a|a <;> rcases costB with b|b <;> omega


end
end Mettapedia.GraphTheory.FourColor.CyclicFiveEightPortConnectivity
