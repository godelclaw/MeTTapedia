import MettapediaFourColor.LocalPortJunctionLight

/-!
# The two arms of a refusal

The four ends at the two pairs have sent two units each.
The outside neighbours used below are forced by those payments.
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Junction
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord Plate
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Moment
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {p a b c d h : W}

theorem Triangle.separated (t : Triangle R p) {x : Fin 5 → W} (s : RimAt R p x) :
    (G.degree (x 1) = 5 → G.degree (x 3) ≠ 5) ∧
    (G.degree (x 4) = 5 → G.degree (x 2) ≠ 5) := by
  obtain ⟨_, y, row, _, _, h2, h3, h4⟩ := t
  obtain ⟨i, e⟩ := row.covers (s.spoke 0)
  rw [agree s (row.add i) (by simpa using e.symm)]
  have n2 : G.degree (y 2) ≠ 5 := by omega
  have n3 : G.degree (y 3) ≠ 5 := by omega
  have n4 : G.degree (y 4) ≠ 5 := by omega
  fin_cases i <;> constructor <;> intro u v <;>
    first | exact n2 u | exact n3 u | exact n4 u | exact n2 v | exact n3 v | exact n4 v

variable [Finite W] (geo : WheelGeometricDomain.Data R)
include geo

theorem arm_left (tri : Triangle R p) (x : G.degree a = 5)
    (left : Corner R h p a) (right : Corner R h d p) : Arm R h d := by
  obtain ⟨b, c, r⟩ := spoke geo tri.1 left right
  exact ⟨p, c, tri.1, (tri.separated r).1 x, Corner.rotate _ geo.triangular
      (Corner.rotate _ geo.triangular (r.order 4)), Corner.rotate _ geo.triangular (r.order 3)⟩

theorem arm_right (tri : Triangle R p) (x : G.degree d = 5)
    (left : Corner R h p a) (right : Corner R h d p) : Arm (reflect R) h a := by
  obtain ⟨b, c, r⟩ := spoke geo tri.1 left right
  exact ⟨p, b, tri.1, (tri.separated r).2 x,
    reflect_corner.mpr (Corner.rotate _ geo.triangular (r.order 0)),
    reflect_corner.mpr (Corner.rotate _ geo.triangular
      (Corner.rotate _ geo.triangular (r.order 1)))⟩

namespace Octagon
variable (dh : G.degree h = 8) {r : Fin 8 → W} (row : RimAt R h r)
  (d2 : G.degree (r 2) ≠ 5) (d5 : G.degree (r 5) = 7) (d7 : G.degree (r 7) = 7)
  (d6 : G.degree (r 6) = 5)
  (f0 : Flank R h (r 0)) (f4 : Flank R h (r 4))
  (pos : 0 < above R h (r 6))

omit geo [Finite W] in
theorem alone_zero (dw : G.degree p = 5) (dd : G.degree h = 8)
    (da : G.degree a = 7) (db : G.degree b ≠ 5) (dc : G.degree c ≠ 5) (de : G.degree d = 7)
    (s : RimAt R p ![h, a, b, c, d]) (l : Arm R h a) (u : Arm (reflect R) h d) :
    above R h p = 0 := by
  have none : Alone G p := by
    intro x e
    obtain ⟨i, rfl⟩ := s.covers e
    fin_cases i <;> simp <;> omega
  have sparse : Light G p := ⟨dw, fun x _ ax _ dx _ => (none x ax dx).elim⟩
  have drop : Refusal R h p := by
    refine ⟨dd, none, ?_⟩
    intro y t eq
    rw [agree t s eq]
    exact ⟨da, de, l, u⟩
  simp [above, sparse, drop]

include dh row d2 d5 d7 d6 f0 f4 pos in
theorem one_tip (l : Arm R h (r 5)) (u : Arm (reflect R) h (r 7)) :
    Found R h ∨ Found (reflect R) h := by
  obtain ⟨b, c, s⟩ := spoke geo d6 (row.order 5) (row.order 6)
  by_cases db : G.degree b = 5
  · exact .inl (singleTip geo dh row d2 s d6 db (by omega) d5 (.inl f0) (.inr f4))
  by_cases dc : G.degree c = 5
  · have t : RimAt (reflect R) (r 6) ![h, r 7, c, b, r 5] := by
      have e : (fun i : Fin 5 => (![h, r 5, b, c, r 7] : Fin 5 → W) (0-i)) =
          ![h, r 7, c, b, r 5] := by funext i; fin_cases i <;> rfl
      rw [← e]
      exact backRow s 0
    exact .inr (singleTip (reflect_geo geo) dh (backRow row 4) d2 t d6 dc
      (show G.degree (r 5) ≠ 5 by omega) d7 (.inl f4.back) (.inr f0.back))
  exact (pos.ne' (alone_zero d6 dh d5 db dc d7 s l u)).elim

end Octagon
end
end FourColor.Augment.Local.Port.Wheel.Parallel.Junction
