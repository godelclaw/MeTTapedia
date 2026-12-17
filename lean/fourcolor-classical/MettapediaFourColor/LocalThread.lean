import MettapediaFourColor.LocalSingular

/-!
# Move a zero along two actual walks

An open walk carries one Klein colour with a source at each end.
Adding two walks cancels repeated edges, so a walk need not be simple.
We retain its support, including which component the change lies in.
-/
namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

variable {V : Type} {G H : SimpleGraph V} {x y z : V}
  {a : Ink} {f k : Sym2 V → Ink}

theorem ink_twice (a : Ink) : a + a = 0 :=
  (show ∀ u : Ink, u + u = 0 by decide +kernel) a

theorem ink_zero (a b : Ink) : a + b = 0 ↔ a = b :=
  (show ∀ u v : Ink, u + v = 0 ↔ u = v by decide +kernel) a b

def pin (x : V) (a : Ink) (i : V) := if i = x then a else 0

def pulse (x y : V) (a : Ink) (e : Sym2 V) := if e = s(x,y) then a else 0

def Boundary (G : SimpleGraph V) (f : Sym2 V → Ink) (r : V → Ink) :=
  ∀ i j k l, G.Adj i j → G.Adj i k → G.Adj i l →
    j ≠ k → j ≠ l → k ≠ l → f s(i,j) + (f s(i,k) + f s(i,l)) = r i

theorem Boundary.add {r t : V → Ink} (b : Boundary G f r) (d : Boundary G k t) :
    Boundary G (f + k) (r + t) := by
  intro i j m l ij im il jm jl ml
  simp only [Pi.add_apply, ← b i j m l ij im il jm jl ml, ← d i j m l ij im il jm jl ml]
  ac_rfl

theorem cancel_ends (u v w : V → Ink) : (u + v) + (v + w) = u + w := by
  rw [← add_assoc,add_assoc u]
  have e : v + v = 0 := funext fun _ => ink_twice _
  rw [e,add_zero]

theorem Boundary.next (b : Boundary G f (pin x a + pin y a))
    (d : Boundary G k (pin y a + pin z a)) :
    Boundary G (f + k) (pin x a + pin z a) := by
  simpa only [cancel_ends] using b.add d

variable [Fintype V] [DecidableRel G.Adj]

theorem list_three (g : Geometry G) {i j k l : V}
    (ij : G.Adj i j) (ik : G.Adj i k) (il : G.Adj i l)
    (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) :
    ∀ t, G.Adj i t → t = j ∨ t = k ∨ t = l := by
  obtain ⟨m,_,_,all⟩ := last_neighbor g ij il jl
  have e := (((all k).mp ik).resolve_left jk.symm).resolve_right kl
  subst m
  exact fun t h => (all t).mp h

theorem pulse_boundary (g : Geometry G) (h : G.Adj x y) (a : Ink) :
    Boundary G (pulse x y a) (pin x a + pin y a) := by
  intro i j k l ij ik il jk jl kl
  have all := list_three g ij ik il jk jl kl
  simp only [pulse,pin,Pi.add_apply,Sym2.eq_iff]
  by_cases u : i = x
  · subst i
    rcases all y h with rfl|rfl|rfl <;>
      simp [ij.ne,ik.ne,il.ne,jk,jl,kl,jk.symm,jl.symm,kl.symm]
  by_cases v : i = y
  · subst i
    rcases all x h.symm with rfl|rfl|rfl <;>
      simp [ij.ne,ik.ne,il.ne,jk,jl,kl,jk.symm,jl.symm,kl.symm]
  simp [u,v]

structure Thread (G H : SimpleGraph V) (x y : V) (a : Ink) (f : Sym2 V → Ink) : Prop where
  ends : Boundary G f (pin x a + pin y a)
  support : ∀ i j, f s(i,j) = 0 ∨ f s(i,j) = a ∧ H.Adj i j ∧ H.Reachable x i

omit [Fintype V] [DecidableRel G.Adj] in
theorem Thread.rev (t : Thread G H x y a f) (p : H.Reachable x y) : Thread G H y x a f :=
  ⟨by rw [add_comm]; exact t.ends,fun i j => (t.support i j).imp_right fun l =>
    ⟨l.1,l.2.1,p.symm.trans l.2.2⟩⟩

theorem one_thread (g : Geometry G) (sub : H ≤ G) (h : H.Adj x y) (a : Ink) :
    Thread G H x y a (pulse x y a) := by
  refine ⟨pulse_boundary g (sub h) a,fun i j => ?_⟩
  simp only [pulse]
  split
  next e =>
    right
    rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨rfl,h,.refl _⟩
    exact ⟨rfl,h.symm,h.reachable⟩
  exact .inl rfl

theorem thread_of_reachable (g : Geometry G) (sub : H ≤ G) (a : Ink)
    (p : H.Reachable x y) : ∃ f, Thread G H x y a f := by
  rw [reachable_iff_reflTransGen] at p
  induction p with
  | refl =>
    refine ⟨0,fun _ _ _ _ _ _ _ _ _ _ => ?_,fun _ _ => .inl rfl⟩
    simp
  | @tail y z w h ih =>
    have r := (reachable_iff_reflTransGen _ _).mpr w
    obtain ⟨f,t⟩ := ih
    have d := one_thread g sub h a
    refine ⟨_,t.ends.next d.ends,fun i j => ?_⟩
    simp only [Pi.add_apply]
    rcases t.support i j with u|⟨u,l,m⟩ <;>
      rcases d.support i j with v|⟨v,e,k⟩
    · exact .inl (by rw [u,v,zero_add])
    · exact .inr ⟨by rw [u,v,zero_add],e,r.trans k⟩
    · exact .inr ⟨by rw [u,v,add_zero],l,m⟩
    exact .inl (by rw [u,v,ink_twice])

end
end FourColor.Augment.Local
