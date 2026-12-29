import MettapediaFourColor.StraightBranchReliefAround

/-!
# The two gaps pay the full excess on a crowded octagon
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

theorem refunds {r : Fin 8 → W} (dh : G.degree h = 8) (row : RimAt R h r)
    (pat : pattern (bits G r)) :
    2 ≤ ∑ p ∈ G.neighborFinset h, (if Passage R h p then 1 else 0 : ℤ) := by
  have a : Passage R h (r 4) := ⟨dh, r, row, pat, .inl rfl⟩
  have b : Passage R h (r 7) := ⟨dh, r, row, pat, .inr rfl⟩
  have sub : ({r 4, r 7} : Finset W) ⊆ G.neighborFinset h := by
    simp [Finset.insert_subset_iff, row.spoke]
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg sub
    (f := fun p => if Passage R h p then (1 : ℤ) else 0) (by intros; split <;> decide))
  rw [Finset.sum_insert (by simpa using row.dist.ne (by decide : (4 : Fin 8) ≠ 7)),
    Finset.sum_singleton, ite_eq_left a, ite_eq_left b]
  decide

variable [Finite W] (no : ¬Supplies R)
include geo no

theorem eight_paid (dh : G.degree h = 8) : charge R h ≤ 20 := by
  obtain ⟨p, hp⟩ := (degree_pos_iff_exists_adj (G := G) (v := h)).mp (by omega)
  obtain ⟨r, row, _⟩ := RimAt.around geo dh hp
  have bound := at_each row eighth (from_eight geo no dh)
  by_cases e : 20 < sumAt eighth (bits G r)
  · obtain ⟨j, hit⟩ := classify _ e
    let s := fun i => r (i+j)
    have tip : RimAt R h s := row.add j
    change obstruction (bits G s) at hit
    rcases hit with long | twin | pat
    · simp only [bits, decide_eq_true_eq] at long
      obtain ⟨a,b,c,d,e⟩ := long
      exact (blockFiveRun geo dh tip (sides no).1 a b c d e).elim
    · simp only [bits, decide_eq_true_eq] at twin
      obtain ⟨a,b,c,d,e,f⟩ := twin
      exact (blockTwinTriples geo dh tip (sides no).1 a b c d e f).elim
    have pay := refunds dh tip pat
    have bills := (at_each tip eighth (from_eight geo no dh)).trans_eq (limit _ pat)
    unfold charge
    omega
  exact ignore_out.trans (bound.trans (not_lt.mp e))

theorem nine_paid (dh : G.degree h = 9) : charge R h ≤ 30 := by
  obtain ⟨p, hp⟩ := (degree_pos_iff_exists_adj (G := G) (v := h)).mp (by omega)
  obtain ⟨r, row, _⟩ := RimAt.around geo dh hp
  apply ignore_out.trans
  apply (at_each row ninth (from_nine geo dh)).trans
  by_contra! e
  obtain ⟨j, hit⟩ := classify_nine _ e
  simp only [bits, decide_eq_true_eq] at hit
  obtain ⟨a,b,c,d,e,f⟩ := hit
  exact blockSixRun geo dh (row.add j) (sides no).1 a b c d e f

end Relief

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
