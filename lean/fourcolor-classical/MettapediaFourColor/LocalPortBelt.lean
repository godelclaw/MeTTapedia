import MettapediaFourColor.LocalPortCirculationGain

/-!
# An alternating rim with prescribed outer triangles

At the hub follow the actual rotation. The neighbours alternate
between fives and sixes. Across an edge pointing from a five to
a six the outer triangle has a six at its tip. In the other
direction it has a five. Only these degrees are prescribed.

Read the two sixes at one step. The first is the outer tip,
the second is the six on the rim. The two opposite exits at
the latter are the next five and the five in its outer triangle.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Triple
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Triangle.Frame (write writes restore)
variable {W : Type} {G : SimpleGraph W} {p q : W → Ink} {x y u v s : W}
  {z : Fin 7 → W} {P : (W → Ink) → Prop}
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Wheel
variable {R : Data G} {h : W} {J Y : Fin 7 → W}
  {S : W → Prop} {r : Fin 6 → W} {e a b : G.Dart}
variable [G.LocallyFinite]

variable {o : W} {t : Fin 6 → W}

def Belt (R : Data G) (o : W) : Prop :=
  ∀ ⦃a b⦄, Corner R o a b →
    (G.degree a = 5 ∧ G.degree b = 6 ∧ ∀ u, Corner R b a u → G.degree u = 6) ∨
    (G.degree a = 6 ∧ G.degree b = 5 ∧ ∀ u, Corner R a u b → G.degree u = 5)

/-- Isolate just the rim and the outer tips. -/
def band (R : Data G) (o u : W) : Prop :=
  G.Adj o u ∨ ∃ a b, Corner R o a b ∧ Corner R b a u

theorem band.tip (tri : Triangular R) (a : Corner R o v x)
    (b : Corner R v u x) : band R o u :=
  .inr ⟨_,_,a,Corner.rotate R tri (Corner.rotate R tri b)⟩

namespace Belt
variable (f : Belt R o)
include f

theorem outer (a : Corner R o x v) (five : G.degree x = 5) (b : Corner R v x h) :
    G.degree v = 6 ∧ G.degree h = 6 := by
  rcases f a with ⟨_,w,g⟩|⟨d,_⟩
  · exact ⟨w,g _ b⟩
  omega

theorem inner (a : Corner R o v x) (five : G.degree x = 5) (b : Corner R v y x) :
    G.degree y = 5 := by
  rcases f a with ⟨_,d,_⟩|⟨_,_,g⟩
  · omega
  exact g _ b

theorem read [Finite W] (geo : WheelGeometricDomain.Data R)
    (a : Corner R o x v) (b : Corner R o v u) (five : G.degree x = 5) :
    ∃ (h : W) (r t : Fin 6 → W),
      Adjacent R (band R o) h r ∧ Second R (band R o) h (r 1) (r 2) t ∧
      r 1 = x ∧ r 2 = v ∧ t 3 = u ∧ Thin G (band R o) (t 3) ∧ Thin G (band R o) (t 4) := by
  have tri := geo.triangular
  obtain ⟨l,c,l0,l1⟩ := RimAt.start geo five (Corner.rotate R tri a)
  have xc : Corner R x (l 2) v := by
    have d : Corner R x (l 2) (l 1) := c.order 1
    rwa [l1] at d
  have hv := Corner.rotate R tri xc
  have vx := Corner.rotate R tri hv
  obtain ⟨six,tip⟩ := f.outer a five vx
  have sh : band R o (l 2) := .inr ⟨_,_,a,vx⟩
  have xy : Corner R x (l 3) (l 2) := c.order 2
  have yh := Corner.rotate R tri (Corner.rotate R tri xy)
  have free : Thin G (band R o) (l 3) := by
    have prev : Corner R x o (l 4) := by
      have d : Corner R x (l 0) (l 4) := c.order 4
      rwa [l0] at d
    have prev' := Corner.rotate R tri prev
    have yx : Corner R x (l 4) (l 3) := c.order 3
    have y' := Corner.rotate R tri yx
    exact ⟨band.tip tri prev' y',f.inner prev' five y'⟩
  obtain ⟨r,row,r0,r1⟩ := RimAt.start geo tip yh
  have r2 : r 2 = v := by
    have d : Corner R (l 2) (r 2) (r 1) := row.order 1
    rw [r1] at d
    exact corner_left_unique d hv
  have pair : Adjacent R (band R o) (l 2) r := by
    refine ⟨row,sh,?_,?_⟩
    · rwa [r0]
    rw [r1]
    exact ⟨.inl a.1,five⟩
  obtain ⟨t,z,t0,t1⟩ := RimAt.start geo six vx
  have t2 : t 2 = o := by
    have d : Corner R v (t 2) (t 1) := z.order 1
    rw [t1] at d
    exact corner_left_unique d (Corner.rotate R tri (Corner.rotate R tri a))
  have t3 : t 3 = u := by
    have d : Corner R v (t 3) (t 2) := z.order 2
    rw [t2] at d
    exact corner_left_unique d (Corner.rotate R tri b)
  have ex : Corner R v (t 4) u := by
    have d : Corner R v (t 4) (t 3) := z.order 3
    rwa [t3] at d
  have du : G.degree u = 5 := by
    rcases f b with ⟨d,_⟩ | ⟨_,d,_⟩
    · omega
    exact d
  refine ⟨l 2,r,t,pair,?_,r1,r2,t3,?_,band.tip tri b ex,f.inner b du ex⟩
  · rw [r1,r2]
    exact ⟨z,.inl b.1,.inl ⟨t0,t1⟩⟩
  rw [t3]
  exact ⟨.inl b.2.1,du⟩

end Belt
end
end FourColor.Augment.Local.Port.Dual.Moment.Triple
