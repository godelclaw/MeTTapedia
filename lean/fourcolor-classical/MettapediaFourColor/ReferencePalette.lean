import FourColor.Color
import Mettapedia.GraphTheory.FourColor.RotationSystemEdgeColoring

/-! # The common palette for edge fields and reference face colours -/

namespace FourColor.PhysicalKempeBoundary
open Mettapedia.GraphTheory.FourColor

/-- An exact identification of the reference and physical Klein palettes. -/
def palette : Color ≃ Mettapedia.GraphTheory.FourColor.Color where
  toFun
    | .c0 => 0
    | .c1 => red
    | .c2 => blue
    | .c3 => purple
  invFun c := if c = 0 then .c0 else if c = red then .c1
    else if c = blue then .c2 else .c3
  left_inv := by decide +kernel
  right_inv := by decide +kernel

@[simp] theorem palette_zero : palette 0 = 0 := rfl
@[simp] theorem palette_symm_zero : palette.symm 0 = 0 := rfl

def paletteAdd : Color ≃+ Mettapedia.GraphTheory.FourColor.Color where
  toEquiv := palette
  map_add' := by decide +kernel

end FourColor.PhysicalKempeBoundary
