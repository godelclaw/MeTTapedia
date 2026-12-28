import MettapediaFourColor.StraightPoleHookClearance
import MettapediaFourColor.StraightPoleShortGaps
import MettapediaFourColor.StraightPoleDirectBound
import MettapediaFourColor.StraightPolePackedSite

/-!
# How an isolated large vertex pays for every visit
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Fintype W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

attribute [local instance] Classical.propDecidable

variable {a b z t : W}

variable {c u : W}


open Port.Wheel Parallel Ternary

open Port.Dual.Moment Fin.NatCast

namespace Incidence

theorem full_capacity {n : ℕ} (f b : Index n → Prop) [DecidablePred f] [DecidablePred b]
    (high : 4 ≤ n) (skip : SkipTwo f) (room : ClearsFive f b)
    (base : (Finset.univ.filter f).card + 6 ≤ n+5) :
    3 * (Finset.univ.filter f).card + (Finset.univ.filter b).card + 18 ≤ 3 * (n+5) := by
  have space := double_space f b skip room
  by_cases zero : (Finset.univ.filter b).card = 0
  · omega
  obtain ⟨i,m⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero zero)
  have mark := (Finset.mem_filter.mp m).2
  by_cases t : n = 4
  · subst n
    have := gap_9 f b skip room mark
    omega
  by_cases t : n = 5
  · subst n
    have := gap_10 f b skip room mark
    omega
  omega

variable (h : StripRules R)
include geo h

theorem solo_spacing {n : ℕ} (d : G.Dart) (num : G.degree d.fst = n + 5)
    (high : 7 ≤ G.degree d.fst) (sep : SoloAt G d.fst) :
    ClearsFive (fun i : Index n => G.degree (petal R d i) = 5)
      (fun i => LastSite G (petal R d i) (petal R d (i+1))) := by
  let z : Index n → W := petal R d
  have pair (i) : Corner R d.fst (z i) (z (i+1)) := hub_corner R d geo.cyclic num i
  intro i mark
  have first := pair (i-2)
  have mid := pair (i-1)
  have last := pair (i+1)
  rw [show i-2+1 = i-1 by rw [show i-2 = i-1-1 by rw [sub_sub,one_add_one_eq_two],sub_add_cancel]] at first
  rw [sub_add_cancel] at mid
  rw [show i+1+1 = i+2 by abel] at last
  obtain ⟨l,u,v,w,r⟩ := hook_clearance geo h sep high mark first mid (pair i) last
  exact ⟨l,u,v,w,r,last_spaced geo d num h.alone high h.shut i mark⟩

end Incidence

end
end FourColor.Augment.Local.Straight.Surround
