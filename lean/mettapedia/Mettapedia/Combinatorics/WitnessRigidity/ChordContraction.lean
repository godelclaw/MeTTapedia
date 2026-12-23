import Mettapedia.Combinatorics.WitnessRigidity.ChordResample

/-!
# The second and fourth moment contractions
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Chord.Moment
open scoped Classical
open Finset Module Locus Trace
variable {I : Type*} [Fintype I] [DecidableEq I] {i j : I}

theorem tt_eval (i : I) (a : F) (Q : Quad (Word I) F) :
    avg (fun x => x (.inl i) * x (.inl i) * (a + Q x x)) = Q (v i) (v i) := by
  apply evaluate i
  intro x z _
  simp_rw [first i x _ z,local_eq]
  exact tt _ _ _ _ _ _

theorem ty_eval (i : I) (a : F) (Q : Quad (Word I) F) :
    avg (fun x => x (.inl i) * x (.inr i) * (a + Q x x)) = mix Q (e i) (v i) := by
  apply evaluate i
  intro x z w
  simp_rw [first i x _ z,second i x _ w,local_eq]
  exact ty _ _ _ _ _ _

theorem yy_eval (n : j ≠ i) (a : F) (Q : Quad (Word I) F) :
    avg (fun x => x (.inr i) * x (.inr j) * (a + Q x x)) = mix Q (v i) (v j) := by
  rw [reduced i,← show side Q (v i) (v j) = mix Q (v i) (v j) from rfl,← probe_y n]
  apply congrArg avg
  funext x
  have g (p : Letter) := (elsewhere n x p).1
  have h (p : Letter) := (installed i x p).2
  simp_rw [g,h,local_eq]
  conv_rhs => rw [← y_only (a+Q (clear i x) (clear i x)) (side Q (e i) (clear i x)) (side Q (v i) (clear i x))
    (Q (e i) (e i)) (mix Q (e i) (v i)) (Q (v i) (v i)),mul_sum]
  exact sum_congr rfl fun p _ => by ring

theorem orthogonal (n : j ≠ i) (a : F) (Q : Quad (Word I) F) :
    avg (fun x => x (.inl i) * x (.inr j) * (a + Q x x)) = 0 := by
  rw [reduced i,← avg_constant (I := I) 0]
  apply congrArg avg
  funext x
  have g (p : Letter) := (elsewhere n x p).1
  have h (p : Letter) := (installed i x p).1
  simp_rw [g,h,local_eq]
  have z := t_only (a+Q (clear i x) (clear i x)) (side Q (e i) (clear i x))
    (side Q (v i) (clear i x)) (Q (e i) (e i)) (mix Q (e i) (v i)) (Q (v i) (v i))
  refine Eq.trans ?_ ((congrArg (fun u => x (.inr j)*u) z).trans (mul_zero _))
  rw [mul_sum]
  exact sum_congr rfl fun p _ => by ring

def drift (Q : Quad (Word I) F) (i : I) :=
  (2 : F) • (mix Q (e i) (v i) • side Q (v i) + Q (v i) (v i) • side Q (e i))

omit [Fintype I] in
theorem sq_eval (Q : Quad (Word I) F) (i : I) (x : Word I) :
    ∑ p, mark p * (p.1 * (Q (install i x p) (install i x p))^2) = drift Q i x := by
  simp_rw [local_sq,t_square]
  simp only [drift,LinearMap.smul_apply,LinearMap.add_apply,smul_eq_mul]
  ring

theorem cross_sq (Q : Quad (Word I) F) (i : I) (k : I ⊕ I)
    (g : ∀ x p, install i (clear i x) p k = x k) :
    avg (fun x => x (.inl i) * x k * (Q x x)^2) =
    avg (fun x => x k * drift Q i (clear i x)) := by
  rw [reduced i]
  apply congrArg avg
  funext x
  have h (p : Letter) := (installed i x p).1
  simp_rw [g,h]
  rw [← sq_eval,mul_sum]
  exact sum_congr rfl fun p _ => by ring

theorem ty_square (n : j ≠ i) (Q : Quad (Word I) F) :
    avg (fun x => x (.inl i) * x (.inr j) * (Q x x)^2) =
    2 * (Q (v i) (v i) * mix Q (e i) (v j) + mix Q (e i) (v i) * mix Q (v i) (v j)) := by
  rw [cross_sq Q i (.inr j) (fun x p => (elsewhere n x p).1),probe_y n]
  simp only [drift,LinearMap.smul_apply,LinearMap.add_apply,smul_eq_mul,side,
    LinearMap.flip_apply,mix]
  ring

theorem tt_square (n : j ≠ i) (Q : Quad (Word I) F) :
    avg (fun x => x (.inl i) * x (.inl j) * (Q x x)^2) = 0 := by
  rw [cross_sq Q i (.inl j) (fun x p => (elsewhere n x p).2),probe_t]

end Mettapedia.Combinatorics.WitnessRigidity.Chord.Moment
