import MettapediaFourColor.LocalPortMomentDistinct
import MettapediaFourColor.LocalPortConfluence

/-!
# Reading a five, six, six, five sector at a seven

The three triangles shared by consecutive neighbours identify
the three duplicated sites. No choice of a colouring enters the reading.
-/
namespace FourColor.Augment.Local.Port.Dual.Rolling.Confluence
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts Moment Pricing
open PlanarCuts.Measure PlanarCuts.Measure.Decagon
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Fin.NatCast

variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {z : Fin 10 → W} {f : Fin 5 → W} {v u : W}

abbrev crown (s : S → W) : Fin 7 → W :=
  ![s (.inr 1),s (.inr 2),s (.inr 3),s (.inr 4),s (.inl 7),s (.inl 8),s (.inl 9)]
abbrev first (s : S → W) : Fin 5 → W :=
  ![s (.inr 0),s (.inl 9),s (.inl 0),s (.inl 1),s (.inr 2)]
abbrev mid (s : S → W) : Fin 6 → W :=
  ![s (.inr 0),s (.inr 1),s (.inl 1),s (.inl 2),s (.inl 3),s (.inr 3)]
abbrev nextMid (s : S → W) : Fin 6 → W :=
  ![s (.inr 0),s (.inr 2),s (.inl 3),s (.inl 4),s (.inl 5),s (.inr 4)]
abbrev last (s : S → W) : Fin 5 → W :=
  ![s (.inr 0),s (.inr 3),s (.inl 5),s (.inl 6),s (.inl 7)]

structure Rows (R : Data G) (z : Fin 10 → W) (f : Fin 5 → W) : Prop where
  hub : RimAt R (f 0) (crown (paste z f))
  x : RimAt R (f 1) (first (paste z f))
  y : RimAt R (f 2) (mid (paste z f))
  mid2 : RimAt R (f 3) (nextMid (paste z f))
  zed : RimAt R (f 4) (last (paste z f))

abbrev centres (u : W) (b : Fin 7 → W) : Fin 5 → W := ![u,b 0,b 1,b 2,b 3]

variable [G.LocallyFinite]

theorem read_rows [Finite W] (geo : WheelGeometricDomain.Data R)
    {b : Fin 7 → W} (hub : RimAt R u b)
    (dx : G.degree (b 0) = 5) (dy : G.degree (b 1) = 6) (dm : G.degree (b 2) = 6)
    (dz : G.degree (b 3) = 5) :
    ∃ z, Rows R z (centres u b) ∧ z 7 = b 4 ∧ z 8 = b 5 ∧ z 9 = b 6 := by
  have tri := geo.triangular
  obtain ⟨x,rx,x0,x1⟩ := RimAt.start geo dx (Corner.rotate _ tri (hub.order 6))
  obtain ⟨y,ry,y0,y1⟩ := RimAt.start geo dy (Corner.rotate _ tri (hub.order 0))
  obtain ⟨m,rm,m0,m1⟩ := RimAt.start geo dm (Corner.rotate _ tri (hub.order 1))
  obtain ⟨r,rr,r0,r1⟩ := RimAt.start geo dz (Corner.rotate _ tri (hub.order 2))
  have x4 : x 4 = b 1 := by
    have q : Corner R (b 0) (x 0) (x 4) := rx.order 4
    rw [x0] at q
    exact corner_right_unique q (Corner.rotate _ tri (Corner.rotate _ tri (hub.order 0)))
  have y5 : y 5 = b 2 := by
    have q : Corner R (b 1) (y 0) (y 5) := ry.order 5
    rw [y0] at q
    exact corner_right_unique q (Corner.rotate _ tri (Corner.rotate _ tri (hub.order 1)))
  have m5 : m 5 = b 3 := by
    have q : Corner R (b 2) (m 0) (m 5) := rm.order 5
    rw [m0] at q
    exact corner_right_unique q (Corner.rotate _ tri (Corner.rotate _ tri (hub.order 2)))
  have r4 : r 4 = b 4 := by
    have q : Corner R (b 3) (r 0) (r 4) := rr.order 4
    rw [r0] at q
    exact corner_right_unique q (Corner.rotate _ tri (Corner.rotate _ tri (hub.order 3)))
  have y2 : y 2 = x 3 := by
    have p : Corner R (b 0) (x 4) (x 3) := rx.order 3
    have q : Corner R (b 1) (y 2) (y 1) := ry.order 1
    rw [x4] at p
    rw [y1] at q
    exact corner_left_unique q (Corner.rotate _ tri p)
  have m2 : m 2 = y 4 := by
    have p : Corner R (b 1) (y 5) (y 4) := ry.order 4
    have q : Corner R (b 2) (m 2) (m 1) := rm.order 1
    rw [y5] at p
    rw [m1] at q
    exact corner_left_unique q (Corner.rotate _ tri p)
  have r2 : r 2 = m 4 := by
    have p : Corner R (b 2) (m 5) (m 4) := rm.order 4
    have q : Corner R (b 3) (r 2) (r 1) := rr.order 1
    rw [m5] at p
    rw [r1] at q
    exact corner_left_unique q (Corner.rotate _ tri p)
  let a : Fin 10 → W := ![x 2,x 3,y 3,y 4,m 3,m 4,r 3,b 4,b 5,b 6]
  let s := paste a (centres u b)
  refine ⟨a, ⟨?_,?_,?_,?_,?_⟩, rfl,rfl,rfl⟩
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
  · have eq : m = nextMid s := by
      funext i
      fin_cases i
      exacts [m0,m1,m2,rfl,rfl,m5]
    exact eq ▸ rm
  · have eq : r = last s := by
      funext i
      fin_cases i
      exacts [r0,r1,r2,rfl,r4]
    exact eq ▸ rr

end FourColor.Augment.Local.Port.Dual.Rolling.Confluence
