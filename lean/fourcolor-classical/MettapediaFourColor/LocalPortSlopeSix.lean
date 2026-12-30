import MettapediaFourColor.LocalPortSlopeCount
import MettapediaFourColor.LocalPortBlinkSlack
import MettapediaFourColor.LocalPortTripleLead
import MettapediaFourColor.LocalPortTollCrown

/-!
# Reading the six opening counts of the second hexagon
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Slope
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts PlanarCuts.Measure
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
noncomputable section

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Fin.NatCast
attribute [local instance] Classical.propDecidable
variable {V : Type} {G : SimpleGraph V} {R : Data G}
  {x y h r s : V} {b : Fin 7 → V}

open Port.Wheel.Parallel.Plate (reflect reflect_geo)
open Straight.Surround.Toll (rev)

variable [G.LocallyFinite] [Fintype V] [DecidableEq V] {P : (V → Ink) → Prop}

theorem readings {z : Fin 6 → V} (row : RimAt R h z)
    (geo : WheelGeometricDomain.Data R) (disk : Divides (erase G (· = h)) z)
    (st : Stable (erase G (· = h)) P) (no : ∀ p, P p → ¬Vertex.Proper G p) :
    ∃ a b c d e : ℤ, 0 ≤ c ∧ 0 ≤ e ∧ a+b+c = d+e ∧
      Six.frequency (slice (erase G (· = h)) P) z = Six.counts a b c d e ∧
      ∀ i, 4 * count P G h (z i) = Six.values a b c d e i := by
  let S := slice (erase G (· = h)) P
  have cl := st.closed
  have good (p) (hp : p ∈ S) : RimWord.Proper (p ∘ z) := fun i =>
    cl.good p hp ⟨(row.spoke _).symm.ne, (row.spoke _).symm.ne, row.edge geo.triangular i⟩
  have all (p) (hp : p ∈ S) : Full (p ∘ z) :=
    row.full st no (Finset.mem_filter.mp hp).2.2 (cl.good p hp)
  obtain ⟨a, b, c, d, e, _, _, nc, _, ne, sum, _, eq⟩ := Six.distribution disk cl good all
  refine ⟨a, b, c, d, e, nc, ne, sum, eq, fun i => ?_⟩
  rw [← row.opening_count st, Six.read_openings good all, eq, Six.load_eq]

namespace Rows

variable {S : V → Prop} (f : Rows R x y h b r s) (blocked : Triple.Blocked R S P)
include f blocked

theorem readings_far (sj : S (b 4)) :
    ∃ a l c d e : ℤ, 0 ≤ c ∧ 0 ≤ e ∧ a+l+c = d+e ∧
      Six.frequency (slice (erase G (· = b 4)) P) (other y h b r s) = Six.counts a l c d e ∧
      ∀ i, 4 * count P G (b 4) (other y h b r s i) = Six.values a l c d e i := by
  have row : RimAt (reflect R) (b 4) (other y h b r s) := by
    rw [reverse]
    simpa only [zero_sub] using rev f.cap 0
  have d : Divides (erase G (· = b 4)) (other y h b r s) := by
    rw [reverse]
    exact reverse_divides (blocked.atlas.six f.cap)
  exact readings row (reflect_geo blocked.atlas.geo) d (blocked.at_one sj) blocked.no

theorem readings_near (sx : S x) (sy : S y) (sh : S h) :
    ∃ a c, Vertex.Tally.Blink.SplitCounts G x y h b P a c := by
  have sub : Stable (erase G (Triangle.inside x y h)) P := by
    apply Triple.restrict blocked.stable
    rintro _ (rfl|rfl|rfl)
    exacts [sx, sy, sh]
  exact Vertex.Tally.Blink.populations blocked.atlas.geo f.core
    (blocked.atlas.five f.core.a) (blocked.atlas.five f.core.b')
    (blocked.atlas.six f.core.c) sub blocked.no

end Rows


end
end FourColor.Augment.Local.Port.Dual.Moment.Slope
