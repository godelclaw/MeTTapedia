import Mettapedia.Combinatorics.WitnessRigidity.JetRoot
import Mettapedia.Combinatorics.WitnessRigidity.JetShift

/-!
# Passing a multiplicity estimate through an arbitrary scalar reading

After translating only the old variables, follow one nonzero
Taylor coefficient of the leading term in the new variable. It
becomes a univariate polynomial of the full head degree.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Jet
open Finset MvPolynomial
open scoped Classical

variable {n : ℕ}

def Pays (p : Test n) (w : Point n → ℚ) : Prop :=
  ∀ x d, (shift x p).coeff d ≠ 0 → pay (Finsupp.degree d) ≤ w x

def head (p : Test (n+1)) := (finSuccEquiv F n p).natDegree
def lead (p : Test (n+1)) := (finSuccEquiv F n p).leadingCoeff

theorem leading {p : Test (n+1)} (z : p ≠ 0) : lead p ≠ 0 :=
  Polynomial.leadingCoeff_ne_zero.mpr ((map_ne_zero_iff _ (finSuccEquiv F n).injective).mpr z)

theorem degree_le {p : Test (n+1)} (z : p ≠ 0) :
    (lead p).totalDegree + head p ≤ p.totalDegree :=
  totalDegree_coeff_finSuccEquiv_add_le p (head p) (leading z)

def line (p : Test (n+1)) (x : Point n) (d : Fin n →₀ ℕ) :=
  extract d ((finSuccEquiv F n p).map (shift x))

theorem line_degree (p : Test (n+1)) (x : Point n) (d : Fin n →₀ ℕ) :
    (line p x d).natDegree ≤ head p := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro i h
  rw [line,extract_coeff,Polynomial.coeff_map,Polynomial.coeff_eq_zero_of_natDegree_lt h]
  simp

theorem line_term (p : Test (n+1)) (x : Point n) (d : Fin n →₀ ℕ) (i : F) (j : ℕ) :
    (Polynomial.taylor i (line p x d)).coeff j =
      (shift (Fin.cons i x) p).coeff (d.cons j) := by
  rw [line,← extract_taylor, extract_coeff,← split,finSuccEquiv_coeff_coeff]

theorem tail_bound {Y : Type*} (p : Test (n+1)) (x : Point n)
    (f : F → Y) (w : Y → ℚ)
    (h : ∀ i e, (shift (Fin.cons i x) p).coeff e ≠ 0 →
      pay (Finsupp.degree e) ≤ w (f i))
    {d : Fin n →₀ ℕ} (a : (shift x (lead p)).coeff d ≠ 0) :
    pay (Finsupp.degree d) * (#(univ.image f) * rate (head p)) ≤
      ∑ y ∈ univ.image f, w y := by
  have z : line p x d ≠ 0 := by
    have e : (line p x d).coeff (head p) ≠ 0 := by
      rw [line, extract_coeff,Polynomial.coeff_map]; exact a
    intro r; simp [r] at e
  have m := pay_pos (Finsupp.degree d)
  have l := scalar_test (line p x d) z f (fun y => w y / pay (Finsupp.degree d)) (by
    intro i j c
    rw [line_term] at c
    have t := h i _ c
    have k : Finsupp.degree (d.cons j) = j + Finsupp.degree d :=
      Finsupp.sum_cons _ _ _
    rw [k,pay_add] at t
    exact (le_div_iff₀ m).mpr t)
  simp_rw [div_eq_mul_inv] at l
  rw [← sum_mul,← div_eq_mul_inv] at l
  rw [mul_comm]
  exact (le_div_iff₀ m).mp ((mul_le_mul_of_nonneg_left
    (rate_anti (line_degree p x d)) (Nat.cast_nonneg _)).trans l)

end Mettapedia.Combinatorics.WitnessRigidity.Jet
