import Mettapedia.GraphTheory.FourColor.CyclicFiveBoundary

/-!
# Small actual shores forced by cyclic-five connectivity

The finite forest bound applies without connectedness of either shore.
A three-edge cut leaves a singleton side; a four-edge cut leaves a side
with exactly two vertices. The statement needs no colouring hypothesis.
-/
namespace FourColor.CyclicSmallShore

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24CubicSmallBoundaryCycle GoertzelV24CubicFourEdgeConnectedSides
open GoertzelV24MinimalTriangleFree

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

theorem one_side_small (regular : G.IsRegularOfDegree 3)
    (cyclic : CyclicallyFiveEdgeConnected G) (side : V → Prop)
    (inside : Nonempty {v // side v}) (outside : Nonempty {v // ¬ side v})
    (small : (crossingEdgeFinset G side).card ≤ 4) :
    Fintype.card {v // side v}+2 ≤ (crossingEdgeFinset G side).card ∨
      Fintype.card {v // ¬ side v}+2 ≤ (crossingEdgeFinset G side).card := by
  by_contra absent
  push Not at absent
  have leftCycle : HasCycleOnSide G side :=
    CyclicFiveBoundary.hasCycle_of_boundary_card_lt_card_add_two
      (fun v => (degree_instance_independent v _ _).trans (regular v)) side inside (by
      have count := card_crossingEdgeFinset_eq_card_crossingSideDart (G := G) side
      have bound := absent.1
      simp only [← Nat.card_eq_fintype_card] at count bound ⊢
      rw [← count]
      exact bound)
  have rightCycle : HasCycleOnSide G (fun v => ¬ side v) :=
    CyclicFiveBoundary.hasCycle_of_boundary_card_lt_card_add_two
      (fun v => (degree_instance_independent v _ _).trans (regular v)) _ outside (by
      have count := card_crossingEdgeFinset_eq_card_crossingSideDart (G := G)
        (fun v => ¬ side v)
      have bound := absent.2
      simp only [← Nat.card_eq_fintype_card] at count bound ⊢
      rw [← count,crossingEdgeFinset_compl]
      exact bound)
  let cut : SmallCyclicEdgeCut G := {
    edgeCut := crossingEdgeFinset G side
    side := side
    hcut_eq := mem_crossingEdgeFinset_iff side
    hcard_le_four := small
    hinside_cycle := leftCycle
    houtside_cycle := rightCycle }
  have lower := cyclic cut
  change 5 ≤ (crossingEdgeFinset G side).card at lower
  omega

theorem triangle (regular : G.IsRegularOfDegree 3)
    (cyclic : CyclicallyFiveEdgeConnected G) (side : V → Prop)
    (inside : Nonempty {v // side v}) (outside : Nonempty {v // ¬ side v})
    (width : (crossingEdgeFinset G side).card = 3) :
    Fintype.card {v // side v} = 1 ∨ Fintype.card {v // ¬ side v} = 1 := by
  have a := Fintype.card_pos_iff.mpr inside
  have b := Fintype.card_pos_iff.mpr outside
  rcases one_side_small regular cyclic side inside outside (by omega) with small | small
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

theorem four (regular : G.IsRegularOfDegree 3)
    (cyclic : CyclicallyFiveEdgeConnected G) (side : V → Prop)
    (inside : Nonempty {v // side v}) (outside : Nonempty {v // ¬ side v})
    (width : (crossingEdgeFinset G side).card = 4) :
    Fintype.card {v // side v} = 2 ∨ Fintype.card {v // ¬ side v} = 2 := by
  have left := card_crossingEdgeFinset_add_twice_internal_eq_three_mul
    (fun v => (degree_instance_independent v _ _).trans (regular v)) side
  have right := card_crossingEdgeFinset_add_twice_internal_eq_three_mul
    (fun v => (degree_instance_independent v _ _).trans (regular v)) (fun v => ¬ side v)
  rw [crossingEdgeFinset_compl] at right
  simp only [Nat.card_eq_fintype_card] at left right
  rcases one_side_small regular cyclic side inside outside (by omega) with small | small
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

theorem two_side_adjacent (regular : G.IsRegularOfDegree 3) (side : V → Prop)
    (card : Nat.card {v // side v} = 2)
    (width : (crossingEdgeFinset G side).card = 4) :
    ∃ u v : V, side u ∧ side v ∧ G.Adj u v ∧
      ∀ w, side w ↔ w = u ∨ w = v := by
  have balance := card_crossingEdgeFinset_add_twice_internal_eq_three_mul
    (fun v => (degree_instance_independent v _ _).trans (regular v)) side
  have internal : Nat.card (G.induce {v | side v}).edgeSet = 1 := by omega
  obtain ⟨edge⟩ := Fintype.card_pos_iff.mp
    (show 0 < Fintype.card (G.induce {v | side v}).edgeSet by
      rw [← Nat.card_eq_fintype_card,internal]
      decide)
  rcases edge with ⟨edge,adjacent⟩
  induction edge using Sym2.inductionOn with
  | _ u v =>
    have different : u ≠ v := fun same => adjacent.ne (congrArg Subtype.val same)
    have pair : ({u,v} : Finset {v // side v}) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_pair different,← Nat.card_eq_fintype_card,card]
    refine ⟨u.val,v.val,u.property,v.property,adjacent,?_⟩
    intro w
    constructor
    · intro member
      have inPair : (⟨w,member⟩ : {v // side v}) ∈ ({u,v} : Finset _) :=
        pair.symm ▸ Finset.mem_univ _
      rcases Finset.mem_insert.mp inPair with same | same
      · exact Or.inl (congrArg Subtype.val same)
      · exact Or.inr (congrArg Subtype.val (Finset.mem_singleton.mp same))
    · rintro (rfl | rfl)
      · exact u.property
      · exact v.property

end
end FourColor.CyclicSmallShore
