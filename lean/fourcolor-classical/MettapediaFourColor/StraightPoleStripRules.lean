import MettapediaFourColor.StraightPoleCappedExterior

/-!
# Local exclusions in both orientations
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

open Port.Dual.Moment ExceptionalCoreCollision BentStrip Fin.NatCast

structure StripRules (R : Data G) : Prop extends LastRules R where
  guard : Protected G
  short : ∀ {k}, Plate.Chart Stair.frame R k → False
  tip : ∀ {k}, Plate.Chart Tip.frame R k → False
  turn : ∀ {k}, Plate.Chart Turn.frame R k → False
  hook : ∀ {k}, Plate.Chart Hook.frame R k → False
  backShort : ∀ {k}, Plate.Chart Stair.frame (Plate.reflect R) k → False
  backHook : ∀ {k}, Plate.Chart Hook.frame (Plate.reflect R) k → False

include geo in
theorem StripRules.site (h : StripRules R) (sep : SoloAt G a) : StripSite R a :=
  ⟨sep,h.cov,h.guard,h.stop,h.alone,fun m => h.bad a m (sep.lone geo m),
    h.across,h.short,h.tip,h.turn⟩

structure HookRule (R : Data G) : Prop where
  across : ∀ {w} {l : Fin 6 → W}, G.degree w = 6 → RimAt R w l →
    G.degree (l 0) = 5 → G.degree (l 1) = 6 → G.degree (l 2) = 6 → G.degree (l 3) = 5 → False
  hook : ∀ {k}, Plate.Chart Hook.frame R k → False
  backShort : ∀ {k}, Plate.Chart Stair.frame (Plate.reflect R) k → False

theorem StripRules.forward (h : StripRules R) : HookRule R :=
  ⟨fun m l => h.across m l 5,h.hook,h.backShort⟩

theorem StripRules.reverse (h : StripRules R) : HookRule (Plate.reflect R) := by
  refine ⟨?_,h.backHook,h.short⟩
  intro w l m row p u v q
  exact h.across m (Hook.reverse_six row 3) 5 q v u p

end
end FourColor.Augment.Local.Straight.Surround
