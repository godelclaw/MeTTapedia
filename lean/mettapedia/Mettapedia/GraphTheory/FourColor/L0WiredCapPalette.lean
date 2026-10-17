import Mettapedia.GraphTheory.FourColor.L0WiredCapPolicy

/-! # Common palette transport for the retained cap

The same permutation acts on every retained and outside observation.
Each component switch and its complete next profile commute with this
common change of palette.
-/

namespace Mettapedia.GraphTheory.FourColor.L0WiredCapPalette

open Color L0WiredCapFinite L0WiredCapPolicy L0CanonicalObstruction
open GoertzelV24PortTangleCommonKempeWeb
open GoertzelV24HexagonPairingTargetAwareBoundary

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def composeGauge (first second : Fin 6) : Fin 6 :=
  let code := 9*(gauge first (gauge second 0)).val+
    3*(gauge first (gauge second 1)).val+(gauge first (gauge second 2)).val
  ⟨[5,7,11,15,19,21].idxOf code % 6,Nat.mod_lt _ (by decide)⟩

def taitPair (g : Fin 6) (p : Fin 3) : TaitColorPair :=
  let a := gauge g (pairColours p).1
  let b := gauge g (pairColours p).2
  if a=0 then (if b=1 then .redBlue else .redPurple)
  else if a=1 then (if b=0 then .redBlue else .bluePurple)
  else if b=0 then .redPurple else .bluePurple

def colorIndex (c : Color) : Col := if c = red then 0 else if c = blue then 1 else 2

theorem palette_index : ∀ c : Color, c ≠ 0 → palette (colorIndex c) = c := by
  decide +kernel
theorem index_palette : ∀ a : Col, colorIndex (palette a) = a := by decide +kernel
theorem palette_ne_zero : ∀ a : Col, palette a ≠ 0 := by decide +kernel
theorem palette_injective : Function.Injective palette := by
  unfold Function.Injective
  decide +kernel

theorem composeGauge_apply : ∀ (g h : Fin 6) (a : Col),
    gauge (composeGauge g h) a = gauge g (gauge h a) := by decide +kernel

theorem active_transport : ∀ (g : Fin 6) (p : Fin 3) (a : Col),
    pairActiveColor (taitPair g p) (palette (gauge g a)) ↔ active p a := by
  unfold pairActiveColor Color.twoColor
  decide +kernel

theorem swap_transport : ∀ (g : Fin 6) (p : Fin 3) (a : Col),
    Color.swap (taitPair g p).colors.1 (taitPair g p).colors.2
      (palette (gauge g a)) = palette (gauge g (L0WiredCapFinite.swap p a)) := by
  decide +kernel

def gaugedWord (s : Profile) (g : Fin 6) : FullereneL0ColourContract.Word :=
  fun i => palette (gauge g (observation s (![7,10,16,17,18,5] i)))


end Mettapedia.GraphTheory.FourColor.L0WiredCapPalette
