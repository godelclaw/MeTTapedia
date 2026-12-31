import MettapediaFourColor.LocalPortMomentDistinct
import MettapediaFourColor.LocalPortFiveSixFiveGain

/-!
# Reading a five, six, five sector at a seven

The two triangles shared by consecutive low neighbours identify
the two duplicated sites. No choice of a colouring enters the reading.
-/
namespace FourColor.Augment.Local.Port.Dual.Rolling.FiveSixFive
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts Moment Pricing
open PlanarCuts.Measure PlanarCuts.Measure.Nine
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Fin.NatCast

variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {z : Fin 9 → W} {f : Fin 4 → W} {v u : W}

abbrev crown (s : S → W) : Fin 7 → W :=
  ![s (.inr 1),s (.inr 2),s (.inr 3),s (.inl 5),s (.inl 6),s (.inl 7),s (.inl 8)]
abbrev first (s : S → W) : Fin 5 → W :=
  ![s (.inr 0),s (.inl 8),s (.inl 0),s (.inl 1),s (.inr 2)]
abbrev mid (s : S → W) : Fin 6 → W :=
  ![s (.inr 0),s (.inr 1),s (.inl 1),s (.inl 2),s (.inl 3),s (.inr 3)]
abbrev last (s : S → W) : Fin 5 → W :=
  ![s (.inr 0),s (.inr 2),s (.inl 3),s (.inl 4),s (.inl 5)]

structure Rows (R : Data G) (z : Fin 9 → W) (f : Fin 4 → W) : Prop where
  hub : RimAt R (f 0) (crown (paste z f))
  x : RimAt R (f 1) (first (paste z f))
  y : RimAt R (f 2) (mid (paste z f))
  zed : RimAt R (f 3) (last (paste z f))

abbrev centres (u : W) (b : Fin 7 → W) : Fin 4 → W := ![u,b 0,b 1,b 2]

variable [G.LocallyFinite]

theorem read_rows [Finite W] (geo : WheelGeometricDomain.Data R)
    {b : Fin 7 → W} (hub : RimAt R u b)
    (dx : G.degree (b 0) = 5) (dy : G.degree (b 1) = 6) (dz : G.degree (b 2) = 5) :
    ∃ z, Rows R z (centres u b) ∧ z 5 = b 3 ∧ z 6 = b 4 ∧ z 7 = b 5 ∧ z 8 = b 6 := by
  have tri := geo.triangular
  obtain ⟨x,rx,x0,x1⟩ := RimAt.start geo dx (Corner.rotate _ tri (hub.order 6))
  obtain ⟨y,ry,y0,y1⟩ := RimAt.start geo dy (Corner.rotate _ tri (hub.order 0))
  obtain ⟨r,rr,r0,r1⟩ := RimAt.start geo dz (Corner.rotate _ tri (hub.order 1))
  have x4 : x 4 = b 1 := by
    have q : Corner R (b 0) (x 0) (x 4) := rx.order 4
    rw [x0] at q
    exact corner_right_unique q (Corner.rotate _ tri (Corner.rotate _ tri (hub.order 0)))
  have y5 : y 5 = b 2 := by
    have q : Corner R (b 1) (y 0) (y 5) := ry.order 5
    rw [y0] at q
    exact corner_right_unique q (Corner.rotate _ tri (Corner.rotate _ tri (hub.order 1)))
  have r4 : r 4 = b 3 := by
    have q : Corner R (b 2) (r 0) (r 4) := rr.order 4
    rw [r0] at q
    exact corner_right_unique q (Corner.rotate _ tri (Corner.rotate _ tri (hub.order 2)))
  have y2 : y 2 = x 3 := by
    have p : Corner R (b 0) (x 4) (x 3) := rx.order 3
    have q : Corner R (b 1) (y 2) (y 1) := ry.order 1
    rw [x4] at p
    rw [y1] at q
    exact corner_left_unique q (Corner.rotate _ tri p)
  have r2 : r 2 = y 4 := by
    have p : Corner R (b 1) (y 5) (y 4) := ry.order 4
    have q : Corner R (b 2) (r 2) (r 1) := rr.order 1
    rw [y5] at p
    rw [r1] at q
    exact corner_left_unique q (Corner.rotate _ tri p)
  let a : Fin 9 → W := ![x 2,x 3,y 3,y 4,r 3,b 3,b 4,b 5,b 6]
  let s := paste a (centres u b)
  refine ⟨a, ⟨?_,?_,?_,?_⟩, rfl,rfl,rfl,rfl⟩
  · have eq : crown s = b := by funext i; fin_cases i <;> rfl
    change RimAt R u (crown s)
    rwa [eq]
  · have eq : x = first s := by
      funext i
      fin_cases i
      exacts [x0,x1,rfl,rfl,x4]
    exact eq ▸ rx
  · have eq : y = mid s := by
      funext i
      fin_cases i
      exacts [y0,y1,y2,rfl,rfl,y5]
    exact eq ▸ ry
  · have eq : r = last s := by
      funext i
      fin_cases i
      exacts [r0,r1,r2,rfl,r4]
    exact eq ▸ rr

end FourColor.Augment.Local.Port.Dual.Rolling.FiveSixFive
