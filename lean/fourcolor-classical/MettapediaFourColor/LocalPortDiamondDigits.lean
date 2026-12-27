import MettapediaFourColor.LocalPortDiamondStream

/-!
# Column streams for actual diamond openings
-/
namespace FourColor.Augment.Local.Port.Dual.Moment
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Diamond

namespace Binary

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Fin.NatCast
variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {x y h t : W} {b : Fin 8 → W} {p q : W → Ink}
variable [G.LocallyFinite] {S : W → Prop} {P : (W → Ink) → Prop}
  {r : Fin 6 → W}
open Triple (rate)
variable [Fintype W] [DecidableEq W] {e f : G.Dart}

/-- M is computed from the sum of the two flanks. There is no
upper bound on the number of columns or on any count. -/
theorem witness {A B L : ℤ} (a : 0 ≤ A) (b : 0 ≤ B)
    (diag : L = (A + B) + A) (bound : L ≤ 2 * B) :
    ∃ c, Stream start A.toNat B.toNat c :=
  ⟨_,of_flanks (M := 3 * B - L) a b diag (by omega) (by omega)⟩

theorem digits (atlas : Atlas R) (step : Rise R S e f)
    (d : Triple.Blocked R S P) :
    ∃ c, Stream start (rate P e).toNat (rate P f).toNat c := by
  cases step with
  | @right h z l c =>
    have dh : G.degree h = 6 := circumference l.row
    have e := c.bound d l.right l.y5 dh (l.row.spoke 3).symm
      (l.row.spoke 2).symm (l.row.edge d.atlas.geo.triangular 2)
    apply witness nonneg nonneg _ e
    simpa only [rate,Site.wire,Triple.dart,add_comm] using (l.identity atlas d).2.2.1
  | @left h z l c =>
    have dh : G.degree h = 6 := circumference l.row
    have e := c.bound d l.left l.x5 dh (l.row.spoke 5).symm
      (l.row.spoke 0).symm (l.row.edge d.atlas.geo.triangular 5).symm
    apply witness nonneg nonneg _ e
    simpa only [rate,Site.wire,Triple.dart,add_comm] using (l.identity atlas d).2.2.2
  | @spine h z k l src c =>
    have dh : G.degree h = 6 := circumference l.row
    have m := (l.identity atlas d).1
    dsimp only at m
    rcases src with rfl|rfl
    · have e := c.bound d l.left l.x5 dh (l.row.spoke 1).symm
        (l.row.spoke 0).symm (l.row.edge d.atlas.geo.triangular 0)
      have u : 0 ≤ count P G h (z 0) := nonneg
      have v : 0 ≤ count P G h (z 2) := nonneg
      have stream := witness (L := count P G h (z 0)) v u (by omega) (by omega)
      exact stream
    have e := c.bound d l.right l.y5 dh (l.row.spoke 1).symm
      (l.row.spoke 2).symm (l.row.edge d.atlas.geo.triangular 1).symm
    have u : 0 ≤ count P G h (z 2) := nonneg
    have v : 0 ≤ count P G h (z 0) := nonneg
    have stream := witness (L := count P G h (z 2)) v u (by omega) (by omega)
    exact stream

theorem replay (atlas : Atlas R) (step : Rise R S e f) (d : Triple.Blocked R S P) :
    2 * rate P e ≤ rate P f := by
  obtain ⟨c,stream⟩ := digits atlas step d
  have eq := read_zero stream
  have pos : 0 ≤ rate P f := nonneg
  omega

end Binary

end Diamond

end
end FourColor.Augment.Local.Port.Dual.Moment
