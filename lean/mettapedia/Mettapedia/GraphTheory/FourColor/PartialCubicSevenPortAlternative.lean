import Mettapedia.GraphTheory.FourColor.PartialCubicDartSevenBoundary

/-! # Seven-port exposure or an exact cyclic five-edge cut

An unexpected internal edge in an odd partial cubic diagram need not
contradict cyclic five-edge connectivity. It supplies an actual five-cut
with both cyclic sides. The alternative is uniform in the diagram size.
-/
namespace Mettapedia.GraphTheory.FourColor.PartialCubicDartSeparation.Realization

open _root_.SimpleGraph GoertzelV24CubicSmallBoundaryCycle GoertzelV24MinimalTriangleFree
open GoertzelV24CubicFourEdgeConnectedSides
noncomputable section
set_option autoImplicit false
variable {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {P : Diagram W} (F : Realization P G)
local instance alternativeEdgeDecidableEq : DecidableEq G.edgeSet := Subtype.instDecidableEq

/-- The geometric failure produces an exact ambient cut, rather than a
cut of an auxiliary coloured graph. A five-cut is an unresolved alternative. -/
theorem seven_ports_or_five_cut
    (injective : Function.Injective F.vertex)
    (ports : Fintype.card (Unpaired (P := P)) = 7)
    (odd : Odd (Fintype.card W)) (large : 6 ≤ Fintype.card W)
    (space : Fintype.card W + 6 ≤ Fintype.card V)
    (regular : G.IsRegularOfDegree 3) (cyclic : CyclicallyFiveEdgeConnected G) :
    (∀ p : Unpaired (P := P), ¬ F.imageSide (F.dart p.val).snd) ∨
      ∃ cut : ExactSizedCyclicEdgeCut G 5, cut.side = F.imageSide := by
  classical
  have card := F.card_imageSide injective
  have upper := F.crossing_card_le
  rw [ports] at upper
  have insideCycle := CyclicFiveBoundary.hasCycle_of_boundary_card_lt_card_add_two
    regular F.imageSide (Fintype.card_pos_iff.mp (by omega)) (by omega)
  have partition := Fintype.card_subtype_compl F.imageSide
  have lower := CyclicFiveBoundary.five_le_crossing_card regular cyclic F.imageSide
    insideCycle (by omega)
  have degree := card_crossingEdgeFinset_add_twice_internal_eq_three_mul (G := G)
    (fun v => (degree_instance_independent v _ _).trans (regular v)) F.imageSide
  rw [card_crossingEdgeFinset_eq_card_crossingSideDart] at degree
  simp only [Nat.card_eq_fintype_card] at degree
  obtain ⟨k,hk⟩ := odd
  have alternatives : Fintype.card (CrossingSideDart G F.imageSide) = 5 ∨
      Fintype.card (CrossingSideDart G F.imageSide) = 7 := by omega
  rcases alternatives with five | seven
  · right
    have complementCard :
        Fintype.card (CrossingSideDart G (fun v => ¬ F.imageSide v)) = 5 := by
      rw [← card_crossingEdgeFinset_eq_card_crossingSideDart,crossingEdgeFinset_compl,
        card_crossingEdgeFinset_eq_card_crossingSideDart,five]
    have outsideCycle := CyclicFiveBoundary.hasCycle_of_boundary_card_lt_card_add_two
      regular (fun v => ¬ F.imageSide v) (Fintype.card_pos_iff.mp (by omega)) (by omega)
    exact ⟨{
      edgeCut := crossingEdgeFinset G F.imageSide
      side := F.imageSide
      hcut_eq := mem_crossingEdgeFinset_iff F.imageSide
      hcard_eq := by rw [card_crossingEdgeFinset_eq_card_crossingSideDart]; exact five
      hinside_cycle := insideCycle
      houtside_cycle := outsideCycle },rfl⟩
  · left
    have onto : Function.Surjective F.crossingIndex := by
      by_contra notOnto
      have strict := Fintype.card_lt_of_injective_not_surjective
        F.crossingIndex F.crossingIndex_injective notOnto
      omega
    intro p
    obtain ⟨d,read⟩ := onto p
    have original := F.crossingIndex_dart d
    rw [read] at original
    exact original.symm ▸ d.2.2

end
end Mettapedia.GraphTheory.FourColor.PartialCubicDartSeparation.Realization
