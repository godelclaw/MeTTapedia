import MettapediaFourColor.LocalPortPhaseChord

/-!
# Reading a chord switch from vertex lists

A list records intermediate vertices. The same edge may occur
more than once. We add the pulse for every traversal, including
the two traversals of an edge used in both directions.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {V : Type} {K F : SimpleGraph V} {x y : V} {a : Ink} {w : List V}

def line (a : Ink) (y : V) : V → List V → Sym2 V → Ink
  | i,[] => pulse i y a
  | i,j::l => pulse i j a + line a y j l

def test (E : V → V → Bool) (y : V) : V → List V → Bool
  | i,[] => E i y
  | i,j::l => E i j && test E y j l

theorem link {E : V → V → Bool} (fit : ∀ i j, E i j → F.Adj i j)
    (ok : test E y x w) : F.Reachable x y := by
  induction w generalizing x with
  | nil => exact (fit x y ok).reachable
  | cons j l ih =>
    obtain ⟨e,k⟩ := Bool.and_eq_true _ _ |>.mp ok
    exact (fit x j e).reachable.trans (ih k)

variable [Fintype V] [DecidableRel K.Adj]

theorem read_line {E : V → V → Bool} (g : Geometry K) (sub : F ≤ K)
    (fit : ∀ i j, E i j → F.Adj i j) (ok : test E y x w) :
    Thread K F x y a (line a y x w) := by
  induction w generalizing x with
  | nil => exact one_thread g sub (fit x y ok) a
  | cons j l ih =>
    obtain ⟨e,w⟩ := Bool.and_eq_true _ _ |>.mp ok
    have d := one_thread g sub (fit x j e) a
    have t := ih w
    rw [line]
    refine ⟨d.ends.next t.ends,fun i k => ?_⟩
    simp only [Pi.add_apply]
    rcases d.support i k with u|⟨u,n,m⟩ <;>
      rcases t.support i k with v|⟨v,h,r⟩
    · exact .inl (by rw [u,v,zero_add])
    · exact .inr ⟨by rw [u,v,zero_add],h,(fit x j e).reachable.trans r⟩
    · exact .inr ⟨by rw [u,v,add_zero],n,m⟩
    exact .inl (by rw [u,v,ink_twice])

omit [Fintype V] [DecidableRel K.Adj] in
theorem on_edge [DecidableEq V] (x y : V) (a : Ink) (e : Sym2 V) :
    pulse x y a e = if e = s(x, y) then a else 0 := by
  unfold pulse
  split <;> simp_all

def readLine [DecidableEq V] (a : Ink) (y : V) (e : Sym2 V) : V → List V → Ink
  | i,[] => if e = s(i, y) then a else 0
  | i,j::l => (if e = s(i, j) then a else 0) + readLine a y e j l

omit [Fintype V] [DecidableRel K.Adj] in
theorem eval_line [DecidableEq V] (e : Sym2 V) :
    line a y x w e = readLine a y e x w := by
  induction w generalizing x with
  | nil => exact on_edge ..
  | cons j l ih => rw [line,Pi.add_apply,on_edge,ih,readLine]

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase
