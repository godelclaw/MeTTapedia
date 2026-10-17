import Mettapedia.GraphTheory.FourColor.CyclicFiveBoundary

/-! # A cyclic shore with at most seven ports has connected complement

In a cyclically five-edge-connected cubic graph, every nonempty component
opposite a known cycle either costs at least five boundary edges, or costs
at least two more boundary edges than vertices. Two components behind a
seven-edge boundary can therefore contain at most three vertices in total.
The argument does not use an embedding or colouring.
-/
namespace Mettapedia.GraphTheory.FourColor.CyclicFiveSevenPortConnectivity

open _root_.SimpleGraph GoertzelV24CubicSmallBoundaryCycle
open GoertzelV24CubicFourEdgeConnectedSides
noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
local instance sevenConnectivityEdgeDecidableEq : DecidableEq G.edgeSet := Subtype.instDecidableEq

theorem component_cost
    (regular : G.IsRegularOfDegree 3) (cyclic : CyclicallyFiveEdgeConnected G)
    (side : V → Prop) (positive : Nonempty {v // side v})
    (opposite : HasCycleOnSide G (fun v => ¬side v)) :
    Fintype.card {v // side v} + 2 ≤ Fintype.card (CrossingSideDart G side) ∨
      5 ≤ Fintype.card (CrossingSideDart G side) := by
  by_cases large : 5 ≤ Fintype.card (CrossingSideDart G side)
  · exact Or.inr large
  left
  by_contra tooSmall
  have inside := CyclicFiveBoundary.hasCycle_of_boundary_card_lt_card_add_two
    regular side positive (by omega)
  let cut : SmallCyclicEdgeCut G := {
    edgeCut := crossingEdgeFinset G side
    side := side
    hcut_eq := mem_crossingEdgeFinset_iff side
    hcard_le_four := by rw [card_crossingEdgeFinset_eq_card_crossingSideDart]; omega
    hinside_cycle := inside
    houtside_cycle := opposite }
  have lower := cyclic cut
  change 5 ≤ (crossingEdgeFinset G side).card at lower
  rw [card_crossingEdgeFinset_eq_card_crossingSideDart] at lower
  exact large lower

theorem complement_connected
    (regular : G.IsRegularOfDegree 3) (cyclic : CyclicallyFiveEdgeConnected G)
    (side : V → Prop) (inside : HasCycleOnSide G side)
    (boundary : Fintype.card (CrossingSideDart G side) ≤ 7)
    (space : 4 ≤ Fintype.card {v // ¬side v}) :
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
  have costA := component_cost regular cyclic A positiveA
    (inside.mono (fun v hs ha => subsetA v ha hs))
  have costB := component_cost regular cyclic B positiveB
    (inside.mono (fun v hs hb => hb.1 hs))
  have cardA : 0 < Fintype.card {v // A v} := Fintype.card_pos_iff.mpr positiveA
  have cardB : 0 < Fintype.card {v // B v} := Fintype.card_pos_iff.mpr positiveB
  change 4 ≤ Fintype.card {v // Q v} at space
  rcases costA with a|a <;> rcases costB with b|b <;> omega

end
end Mettapedia.GraphTheory.FourColor.CyclicFiveSevenPortConnectivity
