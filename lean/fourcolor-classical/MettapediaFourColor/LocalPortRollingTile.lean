import MettapediaFourColor.LocalPortRollingChain
import MettapediaFourColor.LocalPortRollingLedger

/-!
# The three hexagons as their own open patch
-/
namespace FourColor.Augment.Local.Port.Dual.Rolling
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts Moment
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

open Wheel.Parallel Wheel.Parallel.Plate
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap

set_option maxRecDepth 32768

abbrev tile : Plate where
  n := 3
  k := 9
  long := by decide
  row := ![[5, 2, 1, 8, 7, 6],
    [8, 0, 2, 11, 10, 9],
    [0, 5, 4, 3, 11, 1]]
  positive := by intro c; fin_cases c <;> decide

theorem tile_ready : Ready tile :=
  ⟨by decide +kernel,
    Junction.connectedVia tile 2 (by decide +kernel),
    by decide +kernel,
    Junction.connectedVia tile.back (2 : Fin 3) (by decide +kernel),
    by unfold mirrors; decide +kernel⟩

theorem tile_grow : tile.grows [2] [0, 1] = true := by decide +kernel

theorem tile_aligned : Aligned tile id tile.rim := by decide +kernel

variable {W : Type} [Finite W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {a b c d x y : W}

theorem tile_realised (geo : WheelGeometricDomain.Data R)
    (corner : Corner R c b a)
    (da : G.degree a = 6) (db : G.degree b = 6) (dc : G.degree c = 6) :
    Realised R tile ![a, b, c] := by
  obtain ⟨l,row,ea,eb⟩ := RimAt.start geo dc corner
  subst a b
  let z : tile.Label → W := ![l 0, l 1, c, l 3, l 4, l 5, c, c, c, c, c, l 2]
  have atCentre : tile.Outline R [2] z := by
    constructor
    · intro i
      fin_cases i
      · exact da
      · exact db
      · exact dc
    intro i hi
    obtain rfl := List.mem_singleton.mp hi
    intro j
    change Fin 6 at j
    fin_cases j
    · exact row.order 5
    · exact row.order 4
    · exact row.order 3
    · exact row.order 2
    · exact row.order 1
    · exact row.order 0
  obtain ⟨w,ch,fixed⟩ := full_rows geo atCentre tile_grow
  exact ⟨w,ch,fixed.trans (by funext i; change Fin 3 at i; fin_cases i <;> rfl)⟩

theorem tile_native (geo : WheelGeometricDomain.Data R)
    (ab : G.Adj a b) (ac : G.Adj a c) (bc : G.Adj b c)
    (da : G.degree a = 6) (db : G.degree b = 6) (dc : G.degree c = 6) :
    Native R tile ![a, b, c] := by
  rcases geo.triangle_facial c b a bc.symm ab.symm ac with t | t
  · obtain ⟨z,h,k⟩ := tile_realised geo t da db dc
    exact ⟨z,.inl h,k⟩
  obtain ⟨z,h,k⟩ := tile_realised (reflect_geo geo) (reflect_corner.mpr t) da db dc
  exact ⟨z,.inr h,k⟩

theorem tile_rim {z : tile.Label → W} (geo : WheelGeometricDomain.Data R)
    (h : Frame.At R z) (fixed : z ∘ tile.base = ![a, b, c]) :
    z ∘ tile.rim = surround G a b c := by
  have ea := congrFun fixed 0
  have eb := congrFun fixed 1
  have ec := congrFun fixed 2
  change z (tile.base 0) = a at ea
  change z (tile.base 1) = b at eb
  change z (tile.base 2) = c at ec
  rw [← ea, ← eb, ← ec]
  rcases h with h | h
  · exact aligned geo h tile_aligned
  exact aligned (reflect_geo geo) h tile_aligned

end
end FourColor.Augment.Local.Port.Dual.Rolling
