import Mettapedia.Combinatorics.WitnessRigidity.GaussianDualModel

/-!
# The same center still has maximum degree after reversal
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.GaussianDual
open AddMonoidAlgebra Complex PhaseChoice GaussianTerm GaussianStar GaussianRay Finset
open scoped Classical

variable {F G : Frame} {y z v : Row} {i j k : Idx} {S : Finset Row}

noncomputable def turnPoly (p : P) (s u : Term) := rev (p*s.pol)*u.pol

theorem turn_coeff {s u : Term} {d : ℤ} (e : d+s.deg = u.deg) (p : P) (i : ℤ) :
    (turnPoly p s u).coeff i = p.coeff (d-i) * s.phase * u.phase := by
  rw [turnPoly,Term.translate,rev_coeff,Term.translate]
  rw [show -(i-u.deg)-s.deg = d-i by omega]

theorem turn_shape {s u : Term} {d : ℤ} {p : P} (a : Shape p d)
    (e : d+s.deg = u.deg) (b : First (p.coeff d*s.phase*u.phase)) :
    Shape (turnPoly p s u) d := by
  constructor
  · rw [turn_coeff e,sub_zero]
    exact b
  · intro i l
    rw [turn_coeff e,a.after _ (by omega),zero_mul,zero_mul]
  · rw [turn_coeff e,sub_self]
    exact mul_ne_zero (mul_ne_zero a.head s.nz) u.nz
  intro i l
  rw [turn_coeff e,a.before _ (by omega),zero_mul,zero_mul]

structure Turn (F G : Frame) (v : Row) (u : Term) : Prop where
  center : G.C = turnPoly F.C 1 u
  side : ∀ i, G.A i = turnPoly (F.A i) (v i) u
  same : F.D = u.deg
  large : G.D = F.D
  small : G.d = F.d

theorem MatchTop.turn (m : MatchTop F v) : ∃ G u, Turn F G v u := by
  obtain ⟨a,p,q⟩ := orient F.center.top
  let u : Term := ⟨F.D,a,p⟩
  have hc : Shape (turnPoly F.C 1 u) F.D :=
    turn_shape F.center (by simp [u]) (by simpa [u] using q)
  have hs (i) : Shape (turnPoly (F.A i) (v i) u) (F.d i) :=
    turn_shape (F.side i) (m.deg i) (by rw [m.phase]; exact q)
  exact ⟨⟨_,_,_,_,hc,hs,F.high⟩,u,rfl,fun _ => rfl,rfl,rfl,rfl⟩

variable {u : Term}

theorem Turn.solves (t : Turn F G v u) (h : F.Solves y) : G.Solves (upside v y) := by
  have q (i) : G.A i*(upside v y i).pol = rev (F.A i * (y i).pol)*u.pol := by
    have e : F.A i * (v i).pol * (y i*(v i)⁻¹).pol = F.A i*(y i).pol := by
      rw [Term.pol_mul]
      linear_combination F.A i*(y i).pol*(v i).inverse
    rw [t.side,turnPoly,upside,mul_right_comm,← rev_mul,e]
  have z : rev 0 = 0 := by
    apply AddMonoidAlgebra.ext
    ext i
    simp [rev_coeff]
  unfold Frame.Solves
  simp only [q,t.center,turnPoly,Term.pol_one,mul_one]
  rw [Fin.sum_univ_three,← add_mul,← add_mul,← add_mul,← rev_add,← rev_add,← rev_add]
  rw [Frame.Solves,Fin.sum_univ_three] at h
  rw [h,z,zero_mul]

theorem Turn.full (t : Turn F G v u) (f : Full F S) : Full G (S.image (upside v)) := by
  refine ⟨?_,?_,by rw [card_image_of_injective _ (upside_injective v)]; exact f.large⟩
  · intro y p
    obtain ⟨z,m,rfl⟩ := mem_image.mp p
    exact t.solves (f.ok z m)
  intro i e
  rw [t.center,t.side,turnPoly,turnPoly,Term.pol_one,mul_one] at e
  have q := congrArg rev (mul_right_cancel₀ u.pol_ne e)
  rw [rev_rev,rev_rev] at q
  exact f.diff i ((F.center.ratio (F.side i) q.symm).2.symm)

end Mettapedia.Combinatorics.WitnessRigidity.GaussianDual
