import MettapediaFourColor.NativePentagonalCutPurity

/-!
# Two native pentacaps exhaust the twelve source defects

Peeling the two original shores supplies two actual centres, not chosen
coordinate caps. Their complete closed neighbourhoods lie on opposite
dual shores. Each contains six degree-five vertices; Euler leaves only
degree-six vertices elsewhere. This is the geometric pentacap part of
Kutnar--Marušič's Theorem 2.4, with no colouring or minimality assumption.
Whole-cylinder recognition and independent source colouring remain open.
-/
namespace FourColor.NativeAntipodalPentacaps

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24RotationSystemPrimalGraphBacking L0NativeMinimumPerimeter
open NativeTriangularDual NativePentagonalCutPurity

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation)
  (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)

local notation "R" => rotation.toRotationSystem
local notation "N" => native rotation sphere
local notation "H" => graph rotation sphere
local notation "D" => data rotation sphere (NativeFiveSixDual.low degrees)
local notation "P" => primalDartEquiv N (simple rotation sphere (NativeFiveSixDual.low degrees))
local instance dualAdj : DecidableRel (H).Adj := Classical.decRel _

include sphere degrees in
theorem centre_on_shore (cut : ExactSizedCyclicEdgeCut H 5)
    (large : 6 ≤ Nat.card {f // cut.side f})
    (outside : 6 ≤ Nat.card {f // ¬ cut.side f}) :
    ∃ v : V, G.degree v = 5 ∧ (∀ w, G.Adj v w → G.degree w = 5) ∧
      ∀ d : G.Dart, d.fst = v → cut.side (dartOrbitFace R d) := by
  obtain ⟨last,n,chain,terminal,measure⟩ :=
    ExactFiveTerminalPeeling.reaches_five rotation sphere degrees cut outside
  have positive : 0 < n := by omega
  obtain ⟨before,boundary,ten,inside⟩ :=
    ExactFiveTerminalPeeling.Chain.last_peel rotation sphere degrees chain positive
  have count := ExactFivePeeling.interior_count rotation sphere degrees before boundary
  rw [← inside,ten,terminal] at count
  have fifteen : Nat.card {f // before.side f} = 15 := count.symm
  obtain ⟨v,five,all,_⟩ :=
    NativeFiveShoreFilling.five_shore_vertex rotation sphere degrees last terminal
  refine ⟨v,five,?_,?_⟩
  · intro w adjacent
    let d : G.Dart := ⟨(w,v),adjacent.symm⟩
    have source : ((R).phi d).fst = v := (R).vert_phi_eq_vert_alpha d
    have onStar := all ((R).phi d) source
    rw [dartOrbitFace_phi_eq,inside] at onStar
    have original := NativeFifteenPentagons.original_face rotation sphere degrees before boundary
      fifteen ten (P d) onStar
    rw [graph_face_period] at original
    exact original
  · intro d source
    exact ExactFiveTerminalPeeling.Chain.mono rotation sphere degrees chain _ (all d source)

include sphere degrees in
theorem caps_of_cut (cut : ExactSizedCyclicEdgeCut H 5)
    (large : 6 ≤ Nat.card {f // cut.side f})
    (outside : 6 ≤ Nat.card {f // ¬ cut.side f}) :
    ∃ v w : V,
      G.degree v = 5 ∧ (∀ x, G.Adj v x → G.degree x = 5) ∧
      G.degree w = 5 ∧ (∀ x, G.Adj w x → G.degree x = 5) ∧
      Disjoint (cap (G := G) v) (cap (G := G) w) ∧
      cap (G := G) v ∪ cap (G := G) w = SixStarCounting.defects G ∧
      (∀ x, x ∉ cap (G := G) v ∪ cap (G := G) w → G.degree x = 6) := by
  obtain ⟨v,vFive,vNeighbours,vAll⟩ := centre_on_shore rotation sphere degrees cut large outside
  have doubleOutside : 6 ≤ Nat.card {f // ¬ cut.compl.side f} := by
    simpa only [ExactSizedCyclicEdgeCut.compl,not_not] using large
  obtain ⟨w,wFive,wNeighbours,wAll⟩ :=
    centre_on_shore rotation sphere degrees cut.compl outside doubleOutside
  obtain ⟨_,_,_,_,hexagons⟩ :=
    ExactFivePeeling.ten_geometry rotation sphere degrees cut large outside
  obtain ⟨_,_,_,_,oppositeHexagons⟩ :=
    ExactFivePeeling.ten_geometry rotation sphere degrees cut.compl outside doubleOutside
  have left := cap_on_side rotation sphere degrees cut hexagons v vNeighbours vAll
  have right := cap_on_side rotation sphere degrees cut.compl oppositeHexagons w wNeighbours wAll
  have disjoint : Disjoint (cap (G := G) v) (cap (G := G) w) := by
    apply Finset.disjoint_left.mpr
    intro x onLeft onRight
    have five := cap_five v vFive vNeighbours x onLeft
    obtain ⟨y,adjacent⟩ := (G.degree_pos_iff_exists_adj x).mp (by omega)
    let d : G.Dart := ⟨(x,y),adjacent⟩
    exact (right x onRight d rfl) (left x onLeft d rfl)
  have subset : cap (G := G) v ∪ cap (G := G) w ⊆ SixStarCounting.defects G := by
    intro x member
    have five : G.degree x = 5 := by
      rcases Finset.mem_union.mp member with onLeft | onRight
      · exact cap_five v vFive vNeighbours x onLeft
      · exact cap_five w wFive wNeighbours x onRight
    simp only [SixStarCounting.defects,Finset.mem_filter,Finset.mem_univ,true_and]
    omega
  have exactDefects : cap (G := G) v ∪ cap (G := G) w = SixStarCounting.defects G := by
    apply Finset.eq_of_subset_of_card_le subset
    rw [Finset.card_union_of_disjoint disjoint,cap_card v vFive,cap_card w wFive,
      SphericalSixStarSupply.defects_twelve G rotation sphere degrees]
  refine ⟨v,w,vFive,vNeighbours,wFive,wNeighbours,disjoint,exactDefects,?_⟩
  intro x notInCaps
  have notDefect : x ∉ SixStarCounting.defects G := by
    rwa [← exactDefects]
  simpa only [SixStarCounting.defects,Finset.mem_filter,Finset.mem_univ,true_and,
    not_not] using notDefect

include sphere degrees in
theorem from_unfilled (C : cycleGraph 5 ↪g G)
    (unfilled : ¬ ∃ v : V, G.degree v = 5 ∧ ∀ i, G.Adj v (C i)) :
    ∃ v w : V,
      G.degree v = 5 ∧ (∀ x, G.Adj v x → G.degree x = 5) ∧
      G.degree w = 5 ∧ (∀ x, G.Adj w x → G.degree x = 5) ∧
      Disjoint (cap (G := G) v) (cap (G := G) w) ∧
      cap (G := G) v ∪ cap (G := G) w = SixStarCounting.defects G ∧
      (∀ x, x ∉ cap (G := G) v ∪ cap (G := G) w → G.degree x = 6) := by
  obtain ⟨cut,_,large,outside,_,_⟩ :=
    NativeFiveShoreFilling.unfilled_large_shores rotation sphere degrees C unfilled
  exact caps_of_cut rotation sphere degrees cut (by omega) (by omega)

end
end FourColor.NativeAntipodalPentacaps
