import Mettapedia.Combinatorics.WitnessRigidity.ChordContraction

/-!
# The radical of the legal pairing on quadratic functions
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Chord.Moment
open scoped Classical
open Finset Module Locus Trace
variable {I : Type*} [Fintype I] [DecidableEq I] {i j : I}

theorem difference (a b c d e f : F) :
    ∑ p, mark p * (p.2*p.2*localForm a b c d e f p - localForm a b c d e f p) = d := by
  have eq (p : Letter) :
      mark p * (p.2*p.2*localForm a b c d e f p - localForm a b c d e f p) =
      if p.2 = 0 then -(a+p.1*b+p.1^2*d) else 0 := by
    by_cases h : p.2 = 0
    · simp [localForm,h,mark]
    rw [(by decide : ∀ t : F, t ≠ 0 → t*t = 1) _ h,one_mul,sub_self,mul_zero,ite_eq_right h]
  simp_rw [eq]
  rw [Fintype.sum_prod_type]
  simp only [sum_ite_eq',mem_univ,↓reduceIte,sum_neg_distrib,sum_quadratic,neg_neg]

def Null (a : F) (Q : Quad (Word I) F) := ∀ f : Word I → F, Degree f 2 →
  avg (fun x => f x * (a + Q x x)) = 0

variable {a : F} {Q : Quad (Word I) F}

theorem Null.entry (h : Null a Q) (k l : I ⊕ I) :
    avg (fun x => x k * x l * (a + Q x x)) = 0 :=
  by
    have g := Trace.mul grid (coordinate k) (coordinate l)
    exact h (fun x => x k * x l) g

theorem Null.zero (h : Null a Q) : avg (fun x => a + Q x x) = 0 := by
  simpa only [one_mul] using h _ (constant 1 2)

theorem Null.yy (h : Null a Q) (i j : I) : mix Q (v i) (v j) = 0 := by
  by_cases n : j = i
  · subst j
    have e := (tt_eval i a Q).symm.trans (h.entry _ _)
    rw [mix,e,add_zero]
  exact (yy_eval n a Q).symm.trans (h.entry _ _)

theorem Null.ty (h : Null a Q) (i : I) : mix Q (e i) (v i) = 0 :=
  (ty_eval i a Q).symm.trans (h.entry _ _)

theorem Null.tt (h : Null a Q) (i : I) : Q (e i) (e i) = 0 := by
  have g : avg (fun x => x (.inr i)*x (.inr i)*(a+Q x x) - (a+Q x x)) = Q (e i) (e i) := by
    apply evaluate i
    intro x _ v
    simp_rw [second i x _ v,local_eq]
    exact difference _ _ _ _ _ _
  have z := h.zero
  have w := h.entry (.inr i) (.inr i)
  simp only [avg,mul_sub,sum_sub_distrib] at g z w
  rw [w,z,sub_zero] at g
  exact g.symm

theorem expand_left (Q : Quad (Word I) F) (x : Word I) :
    Q x x = ∑ k, x k * Q (basis k) x := by
  have g := congrArg (fun y => Q y x) (coordinates_sum x)
  simpa only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,basis]
    using g.symm

theorem avg_sum {K : Type*} (s : Finset K) (f : K → Word I → F) :
    avg (fun x => ∑ k ∈ s, f k x) = ∑ k ∈ s, avg (f k) := by
  simp only [avg,mul_sum]
  exact sum_comm

theorem Null.constant (h : Null a Q) : a = 0 := by
  have w : avg (fun x => Q x x) = 0 := by
    have p : avg (fun x => Q x x) =
        ∑ k, avg (fun x => x k * Q (basis k) x) := by
      simp_rw [expand_left Q]
      exact avg_sum _ (fun k x => x k * Q (basis k) x)
    rw [p]
    apply sum_eq_zero
    rintro (i|i) _
    · exact t_eval i _
    exact (Trace.vertical i _).trans ((tt_eval i a Q).symm.trans (h.entry _ _))
  have g := h.zero
  have m := avg_constant (I := I) a
  simp only [avg,mul_add,sum_add_distrib] at g w m
  rw [w,m,add_zero] at g
  exact g

end Mettapedia.Combinatorics.WitnessRigidity.Chord.Moment
