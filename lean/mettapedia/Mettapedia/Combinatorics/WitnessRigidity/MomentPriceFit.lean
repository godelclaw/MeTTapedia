import Mettapedia.Combinatorics.WitnessRigidity.MomentPriceDivided

/-!
# Exact polynomial fitting on one more point than the number of coefficients
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.MomentPrice
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
  Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open scoped Classical
variable {A : Type*} [DecidableEq A] {s : Finset A} {v u : A → ℝ} {k : ℕ}
def Fits (k : ℕ) (s : Finset A) (v u : A → ℝ) (ε : ℝ) :=
  ∃ P : Polynomial ℝ, P.natDegree ≤ k ∧ ∀ i ∈ s, |u i - P.eval (v i)| ≤ ε

def direction (x : ℝ) : ℝ := if x < 0 then -1 else 1

theorem absolute (x : ℝ) : x * direction x = |x| := by
  by_cases h : x < 0
  · simp [direction,h,abs_of_neg h]
  simp [direction,h,abs_of_nonneg (not_lt.mp h)]

theorem norm_direction (x : ℝ) : |direction x| = 1 := by unfold direction; split <;> simp

def targets (s : Finset A) (v u : A → ℝ) (i : A) :=
  u i - remainder s v u * direction (coef s v i)

theorem vanish (hv : Set.InjOn v s) (hs : s.Nonempty) (u : A → ℝ) :
    ∑ i ∈ s, coef s v i * targets s v u i = 0 := by
  have he (i) : coef s v i * targets s v u i =
      coef s v i * u i - remainder s v u * |coef s v i| := by
    rw [targets,← absolute]; ring
  simp_rw [he]
  rw [sum_sub_distrib,← mul_sum,← norm,remainder,div_mul_cancel₀ _ (positive hv hs).ne',sub_self]

theorem lowered (P : Polynomial ℝ) (hd : P.degree < ↑(k+2 : ℕ))
    (hc : P.coeff (k+1) = 0) : P.natDegree ≤ k := by
  by_cases h : P = 0
  · simp [h]
  apply Nat.le_of_lt_succ
  rw [Polynomial.natDegree_lt_iff_degree_lt h,Polynomial.degree_lt_iff_coeff_zero]
  intro m hm
  rcases hm.eq_or_lt with rfl|hlt
  · exact hc
  exact (Polynomial.degree_lt_iff_coeff_zero _ _).mp hd _ hlt

theorem shifted (hv : Set.InjOn v s) (hs : s.card = k + 2) (u : A → ℝ) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ k ∧ ∀ i ∈ s, P.eval (v i) = targets s v u i := by
  let P := Lagrange.interpolate s v (targets s v u)
  have he (i) (hi : i ∈ s) : P.eval (v i) = targets s v u i :=
    Lagrange.eval_interpolate_at_node _ hv hi
  have hd : P.degree < s.card := Lagrange.degree_interpolate_lt _ hv
  have ht := leading hv P hd
  rw [sum_congr rfl (fun i hi => congrArg (coef s v i * ·) (he i hi)),
    vanish hv (card_pos.mp (by omega)),hs,show k+2-1 = k+1 by omega] at ht
  exact ⟨P,lowered P (hs ▸ hd) ht.symm,he⟩

theorem fit (hv : Set.InjOn v s) (hs : s.card = k + 2) (u : A → ℝ) :
    Fits k s v u |remainder s v u| := by
  obtain ⟨P,hP,he⟩ := shifted hv hs u
  refine ⟨P,hP,fun i hi => ?_⟩
  rw [he i hi,targets,sub_sub_cancel,abs_mul,norm_direction,mul_one]

end Mettapedia.Combinatorics.WitnessRigidity.MomentPrice
