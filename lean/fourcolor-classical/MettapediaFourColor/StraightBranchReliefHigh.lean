import MettapediaFourColor.StraightBranchReliefSmall

/-!
# Absorbing all the remaining bills from degree eight onward
-/
namespace FourColor.Augment.Local.Straight.Surround.Hinge.Branch
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open Port.Wheel.Parallel Port.Dual Port.Dual.Moment Port.Wheel.Parallel.Junction
open Plate EndCount LeafPay
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {p a b c d h g x y z u v t q w e i j k l : W}

namespace Relief
open Wide Port.Height.Flood

theorem gaps :
    (atFives G h).card +
      ((G.neighborFinset h).filter (fun x => G.degree x ≠ 5)).card = G.degree h := by
  rw [← card_neighborFinset_eq_degree, atFives]
  exact Finset.card_filter_add_card_filter_not _

variable [Finite W] (no : ¬Supplies R)
include geo no

theorem two_missing (dh : G.degree h = 10) : (atFives G h).card ≤ 8 := by
  have some_gap : ∃ p, G.Adj h p ∧ G.degree p ≠ 5 := by
    by_contra! all
    obtain ⟨p, hp⟩ := (degree_pos_iff_exists_adj (G := G) (v := h)).mp (by omega)
    obtain ⟨r, row, _⟩ := RimAt.around geo dh hp
    apply blockSevenRun geo dh row (sides no).1 <;> exact all _ (row.spoke _)
  obtain ⟨p,hp,np⟩ := some_gap
  obtain ⟨r, row, rfl⟩ := RimAt.around geo dh hp
  by_contra! bad
  let s := (G.neighborFinset h).filter (fun x => G.degree x ≠ 5)
  have size := gaps (G := G) (h := h)
  have limited : s.card ≤ 1 := by unfold s; omega
  have mem : r 0 ∈ s := Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hp, np⟩
  have all (i : Fin 10) (ne : i ≠ 0) : G.degree (r i) = 5 := by
    by_contra off
    have m : r i ∈ s := Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr (row.spoke i),off⟩
    exact ne (row.dist (Finset.card_le_one.mp limited _ m _ mem))
  apply blockSevenRun geo dh (row.add 1) (sides no).1 <;> exact all _ (by decide)

theorem one_missing (dh : G.degree h = 11) : (atFives G h).card ≤ 10 := by
  by_contra! bad
  have size := gaps (G := G) (h := h)
  have empty : ((G.neighborFinset h).filter (fun x => G.degree x ≠ 5)) = ∅ :=
    Finset.card_eq_zero.mp (by omega)
  obtain ⟨p, hp⟩ := (degree_pos_iff_exists_adj (G := G) (v := h)).mp (by omega)
  obtain ⟨r, row, _⟩ := RimAt.around geo dh hp
  have all (i : Fin 11) : G.degree (r i) = 5 := by
    by_contra off
    exact Finset.eq_empty_iff_forall_notMem.mp empty _
      (Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr (row.spoke i), off⟩)
  apply blockEightRun geo dh row (sides no).1 <;> exact all _

theorem large (dh : 8 ≤ G.degree h) :
    charge R h + 60 + 5 * ((G.degree h - 12 : ℕ) : ℤ) ≤ 10 * (G.degree h : ℤ) := by
  by_cases a : G.degree h = 8
  · have := eight_paid geo no a
    omega
  by_cases b : G.degree h = 9
  · have := nine_paid geo no b
    omega
  have pay := five_each (h := h) geo (by omega)
  by_cases c : G.degree h = 10
  · have := two_missing geo no c
    omega
  by_cases d : G.degree h = 11
  · have := one_missing geo no d
    omega
  have := gaps (G := G) (h := h)
  omega

end Relief

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
