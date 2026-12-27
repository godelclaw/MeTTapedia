import Mettapedia.Combinatorics.WitnessRigidity.GaussianRayIndependent

/-!
# Rotating the boundary changes an isolated ray but preserves the two positive shifts
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.GaussianRay
open AddMonoidAlgebra Complex PhaseChoice GaussianTerm GaussianStar Finset
open scoped Classical

variable {F : Frame} {y z : Row} {i j k : Idx} {S : Finset Row}

theorem compare (f : Full F S) (h : Tri i j k) (e : base F i = base F j)
    (n : base F i ≠ base F k) :
    ∃ b t u v : Term, b.deg = 0 ∧ b.phase ≠ 1 ∧ t.deg = 0 ∧ 0 < u.deg ∧ 0 < v.deg ∧
      F.A k*b.pol - F.C*t.pol = F.A i + F.A j*u.pol ∧
      F.A k*b.pol - F.C*t.pol = F.A j + F.A i*v.pol := by
  obtain ⟨w,nw,wi,wk⟩ := spin f h e n
  obtain ⟨a,da,oa⟩ := orient_after F.center.start nw
  obtain ⟨b,db,ob⟩ := orient_after (F.side k).start nw
  have nb : b.phase ≠ 1 := fun r => wk (by simpa [r] using ob)
  let m (l : Idx) : Term := if l = k then b else 1
  have mi : m i = 1 := by simp [m,h.2.2.symm]
  have mj : m j = 1 := by simp [m,h.2.1]
  have mk : m k = b := by simp [m]
  have dm (l) : (m l).deg = 0 := by
    rcases h.all l with rfl | rfl | rfl <;> simp [mi,mj,mk,db]
  have om (l) : First (base F l * (m l).phase * w) := by
    rcases h.all l with rfl | rfl | rfl
    · simpa [mi] using wi
    · simpa [mj,e] using wi
    simpa [mk] using ob
  obtain ⟨G,g⟩ := rotate F w nw a m da dm oa om
  have eq (l) : base G l = base F l * (m l).phase * w := by
    simp only [base,g.side,scale_coeff,Term.translate,dm,sub_zero]
  have l : base G i = base G j := by simp [eq,mi,mj,e]
  have r : base G i ≠ base G k := by
    intro z
    rw [eq,mi,Term.phase_one,mul_one,eq,mk] at z
    exact nb (GaussianTerm.First.unit (F.side i).start (F.side k).start
      (s := b) (mul_right_cancel₀ nw z))
  obtain ⟨s,u,v,ds,du,dv,p,q⟩ := twins (g.full f) h l r
  simp only [g.side,g.center,mi,mj,mk,Term.pol_one,mul_one] at p q
  refine ⟨b,a*s,u,v,db,nb,by simp [da,ds],du,dv,?_,?_⟩
  · apply mul_right_cancel₀ g.nz
    rw [Term.pol_mul]
    linear_combination p
  apply mul_right_cancel₀ g.nz
  rw [Term.pol_mul]
  linear_combination q

theorem equal_third (f : Full F S) (h : Tri i j k) (e : base F i = base F j) :
    base F i = base F k := by
  by_contra n
  obtain ⟨s,u,v,ds,du,dv,p,q⟩ := twins f h e n
  obtain ⟨b,t,r,l,db,nb,dt,dr,dl,x,z⟩ := compare f h e n
  have m := binomial_unique (F.side i) (F.side j) (f.distinct.1.ne h.1)
    du dv dr dl (p.symm.trans q) (x.symm.trans z)
  rw [← m] at x
  have a := x.trans p.symm
  apply independent f h e (b.phase-1) (t.phase-s.phase) (sub_ne_zero.mpr nb)
  intro j
  have c := congrArg (fun p : P => p.coeff j) a
  simp only [coeff_sub,Finsupp.sub_apply,Term.translate,db,dt,ds,sub_zero] at c
  linear_combination c

theorem equal (f : Full F S) (u v : Idx) : base F u = base F v := by
  obtain ⟨i,j,k,h,e⟩ := repeat_base f
  have r := equal_third f h e
  have same (l : Idx) : base F i = base F l := by
    rcases h.all l with rfl | rfl | rfl <;> first | rfl | assumption
  exact (same u).symm.trans (same v)

end Mettapedia.Combinatorics.WitnessRigidity.GaussianRay
