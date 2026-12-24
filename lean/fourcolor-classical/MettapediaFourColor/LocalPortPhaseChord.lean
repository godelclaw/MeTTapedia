import MettapediaFourColor.LocalPortPhaseThread

/-!
# Opening a second zero on a chord

Choose a nonzero edge and return between its endpoints on tracks
of the other two values. Adding its value around that circuit
opens one new zero. In a second direction the exact test is now
a pairing on four endpoints. Either of the crossed pairings can
succeed even when each zero considered on its own is blocked.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} {K : SimpleGraph V} {x y u v : V}
  {a b : Ink} {f k h : Sym2 V → Ink}

structure Two (K : SimpleGraph V) (x y u v : V) (f : Sym2 V → Ink) : Prop where
  left : K.Adj x y
  right : K.Adj u v
  apart : s(x, y) ≠ s(u, v)
  closed : Boundary K f 0
  zero : ∀ ⦃i j⦄, K.Adj i j → (f s(i, j) = 0 ↔ s(i, j) = s(x, y) ∨ s(i, j) = s(u, v))

def openAt (f k : Sym2 V → Ink) (u v : V) (a : Ink) :=
  f + (pulse u v a + k)

variable [Fintype V] [DecidableRel K.Adj]

theorem open_two (g : Geometry K) (s : Single K x y f) (nz : a ≠ 0)
    (e : K.Adj u v) (name : f s(u, v) = a) (t : Thread K (tracks K f a) u v a k) :
    Two K x y u v (openAt f k u v a) := by
  have ne : s(x, y) ≠ s(u, v) := by
    intro w
    exact nz (name.symm.trans ((s.zero _ _ e).mpr w.symm))
  have b := (pulse_boundary g e a).add t.ends
  have cancel : ∀ r : V → Ink, r + r = 0 := fun _ => funext fun _ => ink_twice _
  have c : Boundary K f 0 := s.sum
  refine ⟨s.edge,e,ne,by simpa only [cancel,zero_add,openAt] using c.add b,?_⟩
  intro i j ij
  simp only [openAt,Pi.add_apply,pulse]
  by_cases m : s(i, j) = s(u, v)
  · have eq : f s(i, j) = a := m.symm ▸ name
    have r := (t.allowed ij).resolve_right (fun z => z.2.2 eq)
    rw [r,eq,ite_eq_left m,add_zero,ink_twice]
    exact iff_of_true rfl (.inr m)
  rw [ite_eq_right m,zero_add,or_iff_left m]
  rcases t.allowed ij with empty|⟨eq,hz,ha⟩
  · rw [empty,add_zero,s.zero _ _ ij]
  rw [eq,ink_zero]
  exact iff_of_false ha (fun h => hz ((s.zero _ _ ij).mpr h))

theorem Two.demand [DecidableEq V] (p : Two K x y u v f) (g : Geometry K) (b : Ink) :
    amount K (holes b f) = ends b x y + ends b u v := by
  apply amount_eq g
  have eq {i j} (ij : K.Adj i j) :
      holes b f s(i, j) = (pulse x y b + pulse u v b) s(i, j) := by
    simp only [holes,p.zero ij,Pi.add_apply,pulse]
    by_cases w : s(i, j) = s(x, y)
    · simp [w,p.apart]
    simp [w]
  intro i j l m a c d jl jm lm
  rw [eq a,eq c,eq d]
  exact ((pulse_boundary g p.left b).add (pulse_boundary g p.right b)) i j l m a c d jl jm lm

theorem Two.close_iff (p : Two K x y u v f) (g : Geometry K) (nz : b ≠ 0) :
    (∃ h, Routed K b f h) ↔ Pairing (tracks K f b) x y u v := by
  classical
  rw [route_holes g,p.demand g,two_iff nz]

theorem chord (g : Geometry K) (s : Single K x y f) (nz : a ≠ 0)
    (e : K.Adj u v) (name : f s(u, v) = a) (t : Thread K (tracks K f a) u v a k)
    (nb : b ≠ 0) (paths : Pairing (tracks K (openAt f k u v a) b) x y u v) :
    TaitColorable K := by
  have both := open_two g s nz e name t
  obtain ⟨_,r⟩ := (both.close_iff g nb).mpr paths
  exact colour g both.closed nb r

theorem chord_gain (g : Geometry K) (s : Single K x y f) (nz : a ≠ 0)
    (e : K.Adj u v) (name : f s(u, v) = a) (t : Thread K (tracks K f a) u v a k)
    (nb : b ≠ 0) (paths : Pairing (tracks K (openAt f k u v a) b) x y u v)
    {z : V → F2} {U : Finset V} (state : Narrow K z U) : ∃ t, Better K z t :=
  gain_of_tait g state (chord g s nz e name t nb paths)

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase
