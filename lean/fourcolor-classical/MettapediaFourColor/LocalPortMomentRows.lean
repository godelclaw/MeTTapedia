import MettapediaFourColor.LocalPortMomentRim

/-!
# Gluing the neighbourhoods of two fives and a six

Starting at the six, walk around all three centres with the interior
on the same side. At each change of centre the exterior vertex is the
unique third vertex at the given oriented edge. Thus the same vertex
occupies each of the slots shared by two rows.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Fin.NatCast
variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {x y h : W} {k : ℕ} [NeZero k] {z : Fin k → W}

namespace Triangle
variable {b : Fin 7 → W}

abbrev first (y h : W) (b : Fin 7 → W) := ![y,h,b 0,b 1,b 2]
abbrev second (h x : W) (b : Fin 7 → W) := ![h,x,b 2,b 3,b 4]
abbrev third (x y : W) (b : Fin 7 → W) := ![x,y,b 4,b 5,b 6,b 0]

structure Rows (R : Data G) (x y h : W) (b : Fin 7 → W) : Prop where
  a : RimAt R x (first y h b)
  b' : RimAt R y (second h x b)
  c : RimAt R h (third x y b)

theorem glue [Finite W] [G.LocallyFinite] (geo : WheelGeometricDomain.Data R)
    {r : Fin 6 → W} (c : RimAt R h r) (sx : G.degree (r 0) = 5) (sy : G.degree (r 1) = 5) :
    ∃ b, Rows R (r 0) (r 1) h b ∧ b 0 = r 5 ∧ b 4 = r 2 := by
  have corner : Corner R h (r 1) (r 0) := c.order 0
  have cy := Corner.rotate R geo.triangular corner
  have cx := Corner.rotate R geo.triangular cy
  obtain ⟨p,a,p0,p1⟩ := RimAt.start geo sx cx
  obtain ⟨q,t,q0,q1⟩ := RimAt.start geo sy cy
  have xy : p 4 = q 2 := by
    have e : Corner R (r 0) (p 0) (p 4) := a.order 4
    have f : Corner R (r 1) (q 2) (q 1) := t.order 1
    rw [p0] at e
    rw [q1] at f
    exact corner_left_unique (Corner.rotate _ geo.triangular e) f
  have yh : q 4 = r 2 := by
    have e : Corner R (r 1) (q 0) (q 4) := t.order 4
    rw [q0] at e
    exact corner_left_unique (Corner.rotate _ geo.triangular e) (c.order 1)
  have hx : r 5 = p 2 := by
    have e : Corner R h (r 0) (r 5) := c.order 5
    have f : Corner R (r 0) (p 2) (p 1) := a.order 1
    rw [p1] at f
    exact corner_left_unique (Corner.rotate _ geo.triangular e) f
  let z : Fin 7 → W := ![r 5,p 3,p 4,q 3,r 2,r 3,r 4]
  refine ⟨z,⟨?_,?_,?_⟩,rfl,rfl⟩
  · have eq : p = first (r 1) h z := by
      funext i
      fin_cases i
      exacts [p0,p1,hx.symm,rfl,rfl]
    exact eq ▸ a
  · have eq : q = second h (r 0) z := by
      funext i
      fin_cases i
      exacts [q0,q1,xy.symm,rfl,yh]
    exact eq ▸ t
  have eq : third (r 0) (r 1) z = r := by funext i; fin_cases i <;> rfl
  rw [eq]
  exact c

namespace Rows

variable (f : Rows R x y h b)
include f

theorem sector (i : Fin 7) :
    ∃ v, inside x y h v ∧ Corner R v (b (i+1)) (b i) := by
  have a : inside x y h x := .inl rfl
  have y' : inside x y h y := .inr (.inl rfl)
  have c : inside x y h h := .inr (.inr rfl)
  fin_cases i
  exacts [⟨_,a,f.a.order 2⟩,⟨_,a,f.a.order 3⟩,⟨_,y',f.b'.order 2⟩,⟨_,y',f.b'.order 3⟩,
    ⟨_,c,f.c.order 2⟩,⟨_,c,f.c.order 3⟩,⟨_,c,f.c.order 4⟩]

theorem far (i : Fin 7) : ¬inside x y h (b i) := by
  have free {v u t} {k : ℕ} [NeZero k] {r : Fin k → W} (a : RimAt R v r)
      (e : r 0 = u) (l : r 1 = t) (j : Fin k) (s : j ≠ 0) (g : j ≠ 1) :
      r j ≠ v ∧ r j ≠ u ∧ r j ≠ t :=
    ⟨(a.spoke j).symm.ne,fun q => s (a.dist (q.trans e.symm)),fun q => g (a.dist (q.trans l.symm))⟩
  have ax (j : Fin 5) (s : j ≠ 0) (g : j ≠ 1) : ¬inside x y h (first y h b j) := by
    simpa only [inside,not_or] using free f.a (u := y) (t := h) rfl rfl j s g
  have ay (j : Fin 5) (s : j ≠ 0) (g : j ≠ 1) : ¬inside x y h (second h x b j) := by
    obtain ⟨a,c,d⟩ := free f.b' (u := h) (t := x) rfl rfl j s g
    exact fun e => e.elim d (fun m => m.elim a c)
  have ah (j : Fin 6) (s : j ≠ 0) (g : j ≠ 1) : ¬inside x y h (third x y b j) := by
    obtain ⟨a,c,d⟩ := free f.c (u := x) (t := y) rfl rfl j s g
    exact fun e => e.elim c (fun m => m.elim d a)
  fin_cases i
  exacts [ax 2 (by decide) (by decide),ax 3 (by decide) (by decide),ax 4 (by decide) (by decide),
    ay 3 (by decide) (by decide),ay 4 (by decide) (by decide),
    ah 3 (by decide) (by decide),ah 4 (by decide) (by decide)]

theorem account {v s t} (a : inside x y h v) (off : ¬inside x y h s) (out : ¬inside x y h t)
    (c : Corner R v t s) : ∃ i, b i = s ∧ b (i+1) = t := by
  have ex : ¬s = x := fun e => off (.inl e)
  have ey : ¬s = y := fun e => off (.inr (.inl e))
  have eh : ¬s = h := fun e => off (.inr (.inr e))
  have tx : ¬t = x := fun e => out (.inl e)
  have ty : ¬t = y := fun e => out (.inr (.inl e))
  have th : ¬t = h := fun e => out (.inr (.inr e))
  rcases a with rfl|rfl|rfl
  · obtain ⟨i,l,r⟩ := f.a.account c
    fin_cases i
    exacts [(ey l.symm).elim,(eh l.symm).elim,⟨0,l,r⟩,⟨1,l,r⟩,(ty r.symm).elim]
  · obtain ⟨i,l,r⟩ := f.b'.account c
    fin_cases i
    exacts [(eh l.symm).elim,(ex l.symm).elim,⟨2,l,r⟩,⟨3,l,r⟩,(th r.symm).elim]
  obtain ⟨i,l,r⟩ := f.c.account c
  fin_cases i
  exacts [(ex l.symm).elim,(ey l.symm).elim,⟨4,l,r⟩,⟨5,l,r⟩,⟨6,l,r⟩,(tx r.symm).elim]

end Rows
end Triangle
end
end FourColor.Augment.Local.Port.Dual.Moment
