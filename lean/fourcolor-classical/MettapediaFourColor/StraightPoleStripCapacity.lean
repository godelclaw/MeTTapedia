import MettapediaFourColor.StraightPoleMarkedRims

/-!
# Rim capacity in half units of curvature
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}


open Fin.NatCast

theorem strip_capacity {n : ℕ} (f b : Index n → Prop) [DecidablePred f] [DecidablePred b]
    (high : 2 ≤ n) (skip : SkipTwo f) (room : Reserves f b)
    (base : (Finset.univ.filter f).card + 6 ≤ n+5)
    (seven : n = 2 → ∀ i, ¬f i) (eight : n = 3 → ∀ i, f i → ¬f (i+1)) :
    2 * (Finset.univ.filter f).card + (Finset.univ.filter b).card + 12 ≤ 2 * (n+5) := by
  have space := reserved_space f b skip room
  by_cases zero : (Finset.univ.filter b).card = 0
  · omega
  obtain ⟨i,m⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero zero)
  have mark := (Finset.mem_filter.mp m).2
  by_cases s : n = 2
  · have none : Finset.univ.filter f = ∅ := by
      exact Finset.eq_empty_iff_forall_notMem.mpr fun j e => seven s j (Finset.mem_filter.mp e).2
    rw [none,Finset.card_empty] at space ⊢
    omega
  by_cases e : n = 3
  · subst n
    have := marked_eight f b skip (eight rfl) room mark
    omega
  by_cases t : n = 4
  · subst n
    have := marked_nine f b skip room mark
    omega
  omega

end
end FourColor.Augment.Local.Straight.Surround
