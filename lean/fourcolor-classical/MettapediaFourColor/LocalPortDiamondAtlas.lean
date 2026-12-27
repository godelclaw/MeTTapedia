import MettapediaFourColor.LocalPortDiamondMass
import MettapediaFourColor.LocalPortTripleNetwork

/-!
# Coupling the opening counts to a fixed exterior
-/
namespace FourColor.Augment.Local.Port.Dual.Moment
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Diamond

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Fin.NatCast
variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {x y h t : W} {b : Fin 8 → W} {p q : W → Ink}
variable [G.LocallyFinite] {S : W → Prop} {P : (W → Ink) → Prop}
  {r : Fin 6 → W} {e a d : G.Dart}

structure Atlas (R : Data G) : Prop where
  basic : Triple.Atlas R
  cuts : ∀ {x t y h b}, Rows R x t y h b → Divides (erase G (Core x t y h)) b

/-- All four centres must be free in the same exterior. -/
structure Site (R : Data G) (S : W → Prop) (h : W) (r : Fin 6 → W) : Prop where
  row : RimAt R h r
  hub : S h
  left : S (r 0)
  shared : S (r 1)
  right : S (r 2)
  x5 : G.degree (r 0) = 5
  t6 : G.degree (r 1) = 6
  y5 : G.degree (r 2) = 5

abbrev Site.wire (l : Site R S h r) (i : Fin 6) : G.Dart := Triple.dart (l.row.spoke i)

variable [Fintype W] [DecidableEq W]
  (l : Site R S h r) (atlas : Atlas R) (stall : Triple.Blocked R S P)

include l atlas stall

theorem Site.identity : Flux (fun i => count P G h (r i)) := by
  obtain ⟨z,f,q⟩ := glue atlas.basic.geo l.row l.x5 l.t6 l.y5
  have disks : Disks G (r 0) (r 1) (r 2) h z :=
    ⟨atlas.cuts f,atlas.basic.six f.top,atlas.basic.six (f.top.add 1)⟩
  have sub : Stable (erase G (Core (r 0) (r 1) (r 2) h)) P := by
    apply Triple.restrict stall.stable
    rintro j (rfl|rfl|rfl|rfl)
    exacts [l.left,l.shared,l.right,l.hub]
  have mass := f.flux atlas.basic.geo disks sub stall.no
  rw [q] at mass
  exact mass

/-- A spoke at the far end of the axis carries the sum from
the two fives. Each of the other exits carries at least this sum. -/
theorem Site.exits {i : Fin 6} (exit : i ≠ 0 ∧ i ≠ 2) :
    Triple.rate P (l.wire 0) + Triple.rate P (l.wire 2) ≤ Triple.rate P (l.wire i) := by
  obtain ⟨u,v,w,q⟩ := l.identity atlas stall
  dsimp only at u v w q
  have a : 0 ≤ count P G h (r 0) := nonneg
  have b : 0 ≤ count P G h (r 2) := nonneg
  change count P G h (r 0) + count P G h (r 2) ≤ count P G h (r i)
  fin_cases i
  · exact (exit.1 rfl).elim
  · exact le_trans (by omega) u.ge
  · exact (exit.2 rfl).elim
  · exact le_trans (by omega) w.ge
  · exact v.ge
  · exact le_trans (by omega) q.ge

end Diamond

end
end FourColor.Augment.Local.Port.Dual.Moment
