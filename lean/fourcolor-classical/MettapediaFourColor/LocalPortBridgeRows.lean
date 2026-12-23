import MettapediaFourColor.LocalPortMomentDistinct
import MettapediaFourColor.LocalPortBridgeSeeds

/-!
# Reading four stars on the sphere

Start at h with three successive neighbours of degrees 5,6,5.
Rotate each internal triangle to fix the two common ends of the edge
hj, then identify the four shared boundary positions.
-/
namespace FourColor.Augment.Local.Port.Dual.PlanarCuts.Bridge
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord Moment
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} {G : SimpleGraph V} {R : Data G}
  {h j x y : V} {z : Fin 8 → V}

abbrev inside (h j x y v : V) := v = h ∨ v = j ∨ v = x ∨ v = y
abbrev rowH (j x y : V) (z : Fin 8 → V) := ![x,j,y,z 0,z 1,z 2]
abbrev rowJ (h x y : V) (z : Fin 8 → V) := ![y,h,x,z 4,z 5,z 6]
abbrev rowX (h j : V) (z : Fin 8 → V) := ![j,h,z 2,z 3,z 4]
abbrev rowY (h j : V) (z : Fin 8 → V) := ![h,j,z 6,z 7,z 0]

structure Rows (R : Data G) (h j x y : V) (z : Fin 8 → V) : Prop where
  hub : RimAt R h (rowH j x y z)
  mate : RimAt R j (rowJ h x y z)
  top : RimAt R x (rowX h j z)
  bottom : RimAt R y (rowY h j z)

theorem glue [Finite V] [G.LocallyFinite] (geo : WheelGeometricDomain.Data R)
    {r : Fin 6 → V} (row : RimAt R h r) (sx : G.degree (r 0) = 5)
    (sj : G.degree (r 1) = 6) (sy : G.degree (r 2) = 5) :
    ∃ z, Rows R h (r 1) (r 0) (r 2) z := by
  have hj : Corner R h (r 1) (r 0) := row.order 0
  have hy : Corner R h (r 2) (r 1) := row.order 1
  have jx := Corner.rotate _ geo.triangular hj
  have yj := Corner.rotate _ geo.triangular hy
  obtain ⟨p,t,p0,p1⟩ := RimAt.start geo sx (Corner.rotate _ geo.triangular jx)
  obtain ⟨q,b,q0,q1⟩ := RimAt.start geo sy yj
  obtain ⟨s,m,s0,s1⟩ := RimAt.start geo sj (Corner.rotate _ geo.triangular yj)
  have s2 : s 2 = r 0 := by
    have e : Corner R (r 1) (s 2) (s 1) := m.order 1
    rw [s1] at e
    exact corner_left_unique e jx
  have p2 : p 2 = r 5 := by
    have e : Corner R (r 0) (p 2) (p 1) := t.order 1
    have g : Corner R h (r 0) (r 5) := row.order 5
    rw [p1] at e
    exact corner_left_unique e (Corner.rotate _ geo.triangular g)
  have p4 : p 4 = s 3 := by
    have e : Corner R (r 0) (p 0) (p 4) := t.order 4
    have g : Corner R (r 1) (s 3) (s 2) := m.order 2
    rw [p0] at e
    rw [s2] at g
    exact corner_left_unique (Corner.rotate _ geo.triangular e) g
  have q2 : q 2 = s 5 := by
    have e : Corner R (r 2) (q 2) (q 1) := b.order 1
    have g : Corner R (r 1) (s 0) (s 5) := m.order 5
    rw [q1] at e
    rw [s0] at g
    exact corner_left_unique e (Corner.rotate _ geo.triangular g)
  have q4 : q 4 = r 3 := by
    have e : Corner R (r 2) (q 0) (q 4) := b.order 4
    rw [q0] at e
    exact corner_left_unique (Corner.rotate _ geo.triangular e) (row.order 2)
  let z : Fin 8 → V := ![r 3,r 4,r 5,p 3,s 3,s 4,s 5,q 3]
  refine ⟨z,⟨?_,?_,?_,?_⟩⟩
  · have eq : rowH (r 1) (r 0) (r 2) z = r := by funext i; fin_cases i <;> rfl
    rw [eq]
    exact row
  · have eq : s = rowJ h (r 0) (r 2) z := by
      funext i
      fin_cases i
      exacts [s0,s1,s2,rfl,rfl,rfl]
    rw [← eq]
    exact m
  · have eq : p = rowX h (r 1) z := by
      funext i
      fin_cases i
      exacts [p0,p1,p2,rfl,p4]
    rw [← eq]
    exact t
  have eq : q = rowY h (r 1) z := by
    funext i
    fin_cases i
    exacts [q0,q1,q2,rfl,q4]
  rw [← eq]
  exact b

namespace Rows

variable (f : Rows R h j x y z)
include f

theorem sector (i : Fin 8) :
    ∃ v, inside h j x y v ∧ Corner R v (z (i+1)) (z i) := by
  have a : inside h j x y h := .inl rfl
  have b : inside h j x y j := .inr (.inl rfl)
  have c : inside h j x y x := .inr (.inr (.inl rfl))
  have d : inside h j x y y := .inr (.inr (.inr rfl))
  fin_cases i
  exacts [⟨_,a,f.hub.order 3⟩,⟨_,a,f.hub.order 4⟩,
    ⟨_,c,f.top.order 2⟩,⟨_,c,f.top.order 3⟩,⟨_,b,f.mate.order 3⟩,⟨_,b,f.mate.order 4⟩,
    ⟨_,d,f.bottom.order 2⟩,⟨_,d,f.bottom.order 3⟩]

theorem account {v s t} (a : inside h j x y v) (off : ¬inside h j x y s)
    (out : ¬inside h j x y t) (u : Corner R v t s) :
    ∃ i, z i = s ∧ z (i+1) = t := by
  have sh : s ≠ h := fun e => off (.inl e)
  have sj : s ≠ j := fun e => off (.inr (.inl e))
  have sx : s ≠ x := fun e => off (.inr (.inr (.inl e)))
  have sy : s ≠ y := fun e => off (.inr (.inr (.inr e)))
  have tx : t ≠ x := fun e => out (.inr (.inr (.inl e)))
  have ty : t ≠ y := fun e => out (.inr (.inr (.inr e)))
  rcases a with rfl|rfl|rfl|rfl
  · obtain ⟨i,l,r⟩ := f.hub.account u
    fin_cases i
    exacts [(sx l.symm).elim,(sj l.symm).elim,(sy l.symm).elim,
      ⟨0,l,r⟩,⟨1,l,r⟩,(tx r.symm).elim]
  · obtain ⟨i,l,r⟩ := f.mate.account u
    fin_cases i
    exacts [(sy l.symm).elim,(sh l.symm).elim,(sx l.symm).elim,
      ⟨4,l,r⟩,⟨5,l,r⟩,(ty r.symm).elim]
  · obtain ⟨i,l,r⟩ := f.top.account u
    fin_cases i
    exacts [(sj l.symm).elim,(sh l.symm).elim,⟨2,l,r⟩,⟨3,l,r⟩,
      (out (.inr (.inl r.symm))).elim]
  obtain ⟨i,l,r⟩ := f.bottom.account u
  fin_cases i
  exacts [(sh l.symm).elim,(sj l.symm).elim,⟨6,l,r⟩,⟨7,l,r⟩,(out (.inl r.symm)).elim]

end Rows
end
end FourColor.Augment.Local.Port.Dual.PlanarCuts.Bridge
