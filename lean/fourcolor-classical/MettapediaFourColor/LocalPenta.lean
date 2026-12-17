import MettapediaFourColor.LocalChirality
import MettapediaFourColor.LocalHandoff

/-!
# A missing edge on a pentagon

Write the rim in order i,j,k,l,m. With the gap at lm and equal
arm colour a, the spoke colours must be b,a,c,a,a where jk has
colour b and ij has colour c. The mirror image uses the reverse
cyclic order at every vertex.
-/
namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048
attribute [local instance] Classical.propDecidable

variable {V : Type} {G : SimpleGraph V} {R : V → V → V} {i j k l m x y u v : V}
  {a b : Ink} {f : Sym2 V → Ink}

structure Rim (G : SimpleGraph V) (R : V → V → V) (i j k l m : V) : Prop where
  ij : G.Adj i j
  jk : G.Adj j k
  kl : G.Adj k l
  lm : G.Adj l m
  mi : G.Adj m i
  ri : R i m = j
  rj : R j i = k
  rk : R k j = l
  rl : R l k = m
  rm : R m l = i

theorem Rim.step (p : Rim G R i j k l m) : Rim G R j k l m i :=
  ⟨p.jk,p.kl,p.lm,p.mi,p.ij,p.rj,p.rk,p.rl,p.rm,p.ri⟩

theorem Rim.ik (p : Rim G R i j k l m) (r : Rho G R) : i ≠ k :=
  (r.away p.ij.symm).symm.trans_eq p.rj

theorem Locked.agree [Fintype V] [DecidableRel G.Adj] (g : Geometry G)
    (h : Locked G R) (s : EqualArms G x y f a)
    (xu : G.Adj x u) (uy : u ≠ y) (xv : G.Adj x v) (vy : v ≠ y) :
    tip R f u x = tip R f v x := by
  obtain ⟨z,_,e,_,n,_,_⟩ := arms g s.edge.symm
  exact (h s xu uy e n.symm).trans (h s xv vy e n.symm).symm

variable [Fintype V] [DecidableRel G.Adj]

theorem Rho.corner (g : Geometry G) (r : Rho G R) (e : G.Adj i j)
    (t : R i j = k) : R i k ≠ j ∧ R i (R i k) = j := by
  subst k
  exact ⟨(r.three g e).1,(r.three g e).2.2⟩

theorem Rim.mirror (g : Geometry G) (r : Rho G R) (p : Rim G R i j k l m) :
    Rim G (back R) k j i m l :=
  ⟨p.jk.symm,p.ij.symm,p.mi.symm,p.lm.symm,p.kl.symm,
    (r.corner g p.jk.symm p.rk).2,(r.corner g p.ij.symm p.rj).2,
    (r.corner g p.mi.symm p.ri).2,(r.corner g p.lm.symm p.rm).2,
    (r.corner g p.kl.symm p.rl).2⟩

theorem tip_sum (g : Geometry G) (r : Rho G R) (e : G.Adj i j)
    (d : Boundary G f 0) : tip (back R) f i j = f s(i,j) + tip R f i j := by
  obtain ⟨t,u,_⟩ := r.three g e
  have b := d i _ _ _ e (r.near e) (r.near (r.near e)) (r.away e).symm t.symm u.symm
  exact (show ∀ a b c : Ink, a+(b+c) = 0 → c = a+b by decide +kernel) _ _ _ b

theorem Locked.mirror (g : Geometry G) (r : Rho G R) (h : Locked G R) : Locked G (back R) := by
  intro x y f a s u v xu uy yv vx
  have t : Boundary G f 0 := s.sum
  rw [tip_sum g r xu.symm t,tip_sum g r yv.symm t,h s xu uy yv vx,
    Sym2.eq_swap (a := u),Sym2.eq_swap (a := v),s.left _ xu uy,s.right _ yv vx]

theorem Rim.spoke (g : Geometry G) (r : Rho G R) (p : Rim G R i j k l m)
    (d : Boundary G f 0) : f s(i,R i j) = f s(i,m) + f s(i,j) := by
  have t := tip_sum g r p.mi.symm d
  simp only [tip,back,p.ri] at t
  exact t

structure Reading (G : SimpleGraph V) (R : V → V → V) (i j k l m : V)
    (f : Sym2 V → Ink) (a b : Ink) : Prop where
  nonzero : b ≠ 0
  ne : b ≠ a
  pair : f s(j,k) = b
  first : f s(i,R i j) = b
  middle : f s(j,R j k) = a
  last : f s(k,R k l) = f s(i,j)
  hi : (tracks G f b).Adj m i
  mid : (tracks G f b).Adj i j
  low : (tracks G f b).Adj l k

theorem Rim.read (g : Geometry G) (r : Rho G R) (p : Rim G R i j k l m)
    (s : EqualArms G l m f a) : Reading G R i j k l m f a (f s(j,k)) := by
  have h : Boundary G f 0 := s.sum
  have kx := p.step.step.ik r
  have im := p.step.step.step.ik r
  have jx := p.step.ik r
  have jm := p.step.step.step.step.ik r
  have ik := p.ik r
  have iout : ¬ (i = l ∨ i = m) := not_or.mpr ⟨im.symm,p.mi.ne.symm⟩
  have jout : ¬ (j = l ∨ j = m) := not_or.mpr ⟨jx,jm.symm⟩
  have kout : ¬ (k = l ∨ k = m) := not_or.mpr ⟨p.kl.ne,kx⟩
  have mi := s.right i p.mi im.symm
  have kl := s.left k p.kl.symm kx
  have z := s.nonzero jout p.jk
  have w := s.nonzero iout p.ij
  have ba : f s(j,k) ≠ a := by
    intro e
    apply jx
    exact s.distinct g kout p.jk.symm p.kl (by rw [Sym2.eq_swap (a := k) (b := j),
      Sym2.eq_swap (a := k) (b := l),e,kl])
  have ca : f s(i,j) ≠ a := fun e => jm.symm (s.distinct g iout p.ij p.mi.symm
    (by rw [Sym2.eq_swap (a := i) (b := m),e,mi]))
  have cb : f s(i,j) ≠ f s(j,k) := fun e => ik (s.distinct g jout p.ij.symm p.jk
    (by rw [Sym2.eq_swap,e]))
  have eq := (show ∀ a b c : Ink, a ≠ 0 → b ≠ 0 → c ≠ 0 → b ≠ a → c ≠ a → c ≠ b →
    a+c = b ∧ c+b = a ∧ b+a = c by decide +kernel) _ _ _ s.live z w ba ca cb
  refine ⟨z,ba,rfl,?_,?_,?_,(on_track p.mi).mpr ?_,(on_track p.ij).mpr ⟨w,cb⟩,
    (on_track p.kl.symm).mpr ?_⟩
  · rw [p.spoke g r h,Sym2.eq_swap (a := i) (b := m),mi,eq.1]
  · rw [p.step.spoke g r h,Sym2.eq_swap (a := j) (b := i),eq.2.1]
  · rw [p.step.step.spoke g r h,Sym2.eq_swap (a := k) (b := j),
      Sym2.eq_swap (a := k) (b := l),kl,eq.2.2]
  · rw [mi]; exact ⟨s.live,ba.symm⟩
  rw [kl]; exact ⟨s.live,ba.symm⟩

end
end FourColor.Augment.Local
