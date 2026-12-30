import MettapediaFourColor.LocalPortRollingHinge

/-!
# A single central row supplies each chart
-/
namespace FourColor.Augment.Local.Port.Dual.Rolling
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts Moment
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

open Wheel.Parallel Wheel.Parallel.Plate
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap

variable {W : Type} [Finite W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {a b c d e : W}

theorem seed_native (geo : WheelGeometricDomain.Data R)
    (h : Turn G a b c d) (t : Turn G b c d e)
    (da : G.degree a = 5) (db : G.degree b = 5) (dc : G.degree c = 6) (dd : G.degree d = 6)
    (de : G.degree e = 6) :
    Native R seed ![a, b, c, d, e] := by
  apply orient geo h
  intro U g f
  obtain ⟨l, row, ea, eb, ed⟩ := h.rim g dc f
  have ee := t.extra g row eb ed
  subst a b d e
  let z : seed.Label → W := ![l 0, l 1, c, l 2, l 3, c, c, l 4, l 5, c, c, c, c, c]
  have atCentre : seed.Outline U [2] z := by
    constructor
    · intro i
      fin_cases i
      · exact da
      · exact db
      · exact dc
      · exact dd
      · exact de
    intro i hi
    obtain rfl := List.mem_singleton.mp hi
    intro j
    change Fin 6 at j
    fin_cases j
    · exact row.order 2
    · exact row.order 1
    · exact row.order 0
    · exact row.order 5
    · exact row.order 4
    · exact row.order 3
  obtain ⟨w, ch, fixed⟩ := full_rows g atCentre seed_grow
  exact ⟨w, ch, fixed.trans (by funext i; change Fin 5 at i; fin_cases i <;> rfl)⟩

theorem move_native (geo : WheelGeometricDomain.Data R)
    (h : Turn G a b c d)
    (da : G.degree a = 6) (db : G.degree b = 6) (dc : G.degree c = 6) (dd : G.degree d = 6) :
    Native R move ![a, b, c, d] := by
  apply orient geo h
  intro U g f
  obtain ⟨l, row, ea, eb, ed⟩ := h.rim g dc f
  subst a b d
  let z : move.Label → W := ![l 0, l 1, c, l 2, l 3, l 4, l 5, c, c, c, c, c, c, c]
  have atCentre : move.Outline U [2] z := by
    constructor
    · intro i
      fin_cases i
      · exact da
      · exact db
      · exact dc
      · exact dd
    intro i hi
    obtain rfl := List.mem_singleton.mp hi
    intro j
    change Fin 6 at j
    fin_cases j
    · exact row.order 1
    · exact row.order 0
    · exact row.order 5
    · exact row.order 4
    · exact row.order 3
    · exact row.order 2
  obtain ⟨w, ch, fixed⟩ := full_rows g atCentre move_grow
  exact ⟨w, ch, fixed.trans (by funext i; change Fin 4 at i; fin_cases i <;> rfl)⟩

theorem stop_native (geo : WheelGeometricDomain.Data R)
    (h : Turn G a b c d)
    (da : G.degree a = 6) (db : G.degree b = 6) (dc : G.degree c = 6) (dd : G.degree d = 5) :
    Native R stop ![a, b, c, d] := by
  apply orient geo h
  intro U g f
  obtain ⟨l, row, ea, eb, ed⟩ := h.rim g dc f
  subst a b d
  let z : stop.Label → W := ![l 0, l 1, c, l 2, l 3, l 4, l 5, c, c, c, c, c, c]
  have atCentre : stop.Outline U [2] z := by
    constructor
    · intro i
      fin_cases i
      · exact da
      · exact db
      · exact dc
      · exact dd
    intro i hi
    obtain rfl := List.mem_singleton.mp hi
    intro j
    change Fin 6 at j
    fin_cases j
    · exact row.order 1
    · exact row.order 0
    · exact row.order 5
    · exact row.order 4
    · exact row.order 3
    · exact row.order 2
  obtain ⟨w, ch, fixed⟩ := full_rows g atCentre stop_grow
  exact ⟨w, ch, fixed.trans (by funext i; change Fin 4 at i; fin_cases i <;> rfl)⟩


end
end FourColor.Augment.Local.Port.Dual.Rolling
