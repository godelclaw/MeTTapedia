import MettapediaFourColor.LocalPortSlopePalette

/-!
# Four impossible patterns on the two-hexagon boundary
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Slope
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts PlanarCuts.Measure
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
noncomputable section

variable {b : Measure 8}

def Missing (b : Measure 8) (v : Rim) := b.mass v = 0

theorem Missing.avoid {w v : Rim} {i} (h : Missing b v) (colors : Uniform b)
    (pat : Looks i w v) (pos : 0 < b.mass w) : False := pos.ne ((colors pat).trans h).symm

theorem collapse (colors : Uniform b) (avoid : Avoid b) :
    Missing b ![0, A, 0, A, 0, A, B, A] ∧ Missing b ![0, A, 0, A, 0, A, B, C] ∧
    Missing b ![0, A, 0, A, 0, B, 0, C] ∧ Missing b ![0, A, B, A, B, C, 0, B] := by
  have z := vanish avoid
  have k := vanish' avoid
  rw [colors (i := 6) (w := ![0, B, 0, B, 0, B, A, B]) (v := ![0, A, 0, A, 0, A, B, A])
    (by decide +kernel)] at z
  rw [colors (i := 5) (w := ![0, B, 0, B, 0, C, 0, C]) (v := ![0, A, 0, A, 0, B, 0, B])
    (by decide +kernel)] at k
  have h0 := squeeze avoid
  rw [colors (i := 6) (w := ![0, B, 0, B, 0, B, A, C]) (v := ![0, A, 0, A, 0, A, B, C])
    (by decide +kernel)] at h0
  rw [colors (i := 4) (w := ![0, B, 0, B, A, B, 0, C]) (v := ![0, A, 0, A, B, A, 0, C])
    (by decide +kernel)] at h0
  rw [colors (i := 4) (w := ![0, B, 0, B, A, B, A, C]) (v := ![0, A, 0, A, B, A, B, C])
    (by decide +kernel)] at h0
  have h1 := step1 avoid
  have h2 := step2 avoid
  rw [colors (i := 3) (w := ![0, B, 0, C, 0, A, 0, B]) (v := ![0, A, 0, B, 0, C, 0, A])
    (by decide +kernel)] at h2
  rw [colors (i := 5) (w := ![0, B, 0, B, 0, A, 0, C]) (v := ![0, A, 0, A, 0, B, 0, C])
    (by decide +kernel)] at h2
  rw [colors (i := 3) (w := ![0, B, 0, C, 0, A, 0, C]) (v := ![0, A, 0, B, 0, C, 0, B])
    (by decide +kernel)] at h2
  have h3 := step3 avoid
  rw [colors (i := 2) (w := ![0, B, A, B, C, B, 0, A]) (v := ![0, A, B, A, C, A, 0, B])
    (by decide +kernel)] at h3
  rw [colors (i := 4) (w := ![0, B, 0, B, C, B, 0, A]) (v := ![0, A, 0, A, B, A, 0, C])
    (by decide +kernel)] at h3
  have h4 := step4 avoid
  rw [colors (i := 4) (w := ![0, B, 0, B, C, B, C, A]) (v := ![0, A, 0, A, B, A, B, C])
    (by decide +kernel)] at h4
  rw [colors (i := 3) (w := ![0, B, 0, C, B, C, B, A]) (v := ![0, A, 0, B, A, B, A, C])
    (by decide +kernel)] at h4
  have h5 := step5 avoid
  rw [colors (i := 3) (w := ![0, B, 0, A, 0, C, 0, C]) (v := ![0, A, 0, B, 0, C, 0, C])
    (by decide +kernel)] at h5
  rw [colors (i := 3) (w := ![0, B, 0, A, 0, C, 0, B]) (v := ![0, A, 0, B, 0, C, 0, A])
    (by decide +kernel)] at h5
  have h6 := step6 avoid
  have h7 := step7 avoid
  rw [colors (i := 3) (w := ![0, B, 0, C, B, A, B, C]) (v := ![0, A, 0, B, A, C, A, B])
    (by decide +kernel)] at h7
  rw [colors (i := 2) (w := ![0, B, A, B, C, 0, B, C]) (v := ![0, A, B, A, C, 0, A, C])
    (by decide +kernel)] at h7
  have h8 := step8 avoid
  have h9 := step9 avoid
  rw [colors (i := 2) (w := ![0, B, C, B, A, 0, B, A]) (v := ![0, A, B, A, C, 0, A, C])
    (by decide +kernel)] at h9
  rw [colors (i := 2) (w := ![0, B, C, B, A, 0, C, A]) (v := ![0, A, B, A, C, 0, B, C])
    (by decide +kernel)] at h9
  have h10 := step10 avoid
  rw [colors (i := 2) (w := ![0, B, A, B, C, 0, A, C]) (v := ![0, A, B, A, C, 0, B, C])
    (by decide +kernel)] at h10
  rw [colors (i := 2) (w := ![0, B, A, B, C, A, 0, C]) (v := ![0, A, B, A, C, B, 0, C])
    (by decide +kernel)] at h10
  have h11 := step11 avoid
  rw [colors (i := 2) (w := ![0, B, C, B, A, C, 0, C]) (v := ![0, A, B, A, C, B, 0, B])
    (by decide +kernel)] at h11
  rw [colors (i := 2) (w := ![0, B, C, B, A, B, 0, C]) (v := ![0, A, B, A, C, A, 0, B])
    (by decide +kernel)] at h11
  unfold Missing
  omega


end
end FourColor.Augment.Local.Port.Dual.Moment.Slope
