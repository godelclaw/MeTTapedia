import Mettapedia.Combinatorics.WitnessRigidity.JetTail

/-!
# Vanishing orders as lower bounds on Taylor degrees
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Jet
open Finset MvPolynomial
open scoped Classical

variable {n : ℕ} {x : Point n} {p q : Test n} {a b : ℕ}

def Vanishes (x : Point n) (p : Test n) (a : ℕ) :=
  ∀ d, (shift x p).coeff d ≠ 0 → a ≤ Finsupp.degree d

theorem trivial_order (x : Point n) (p : Test n) : Vanishes x p 0 :=
  fun _ _ => Nat.zero_le _

theorem order_one (e : eval x p = 0) : Vanishes x p 1 := by
  intro d h
  apply Nat.pos_of_ne_zero
  intro r
  rw [Finsupp.degree_eq_zero_iff] at r
  exact h (r.symm ▸ (shift_zero x p).trans e)

theorem term_mul {d : Fin n →₀ ℕ} (h : (shift x (p*q)).coeff d ≠ 0) :
    ∃ i j, i + j = d ∧ (shift x p).coeff i ≠ 0 ∧ (shift x q).coeff j ≠ 0 := by
  rw [map_mul,coeff_mul] at h
  obtain ⟨⟨i,j⟩,m,v⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨i,j,mem_antidiagonal.mp m,left_ne_zero_of_mul v,right_ne_zero_of_mul v⟩

theorem Vanishes.mul (h : Vanishes x p a) (g : Vanishes x q b) :
    Vanishes x (p*q) (a+b) := by
  intro d r
  obtain ⟨i,j,rfl,c,u⟩ := term_mul r
  rw [map_add]
  exact Nat.add_le_add (h i c) (g j u)

theorem vanish_sum {I : Type*} (s : Finset I) (f : I → Test n)
    (h : ∀ i ∈ s, Vanishes x (f i) a) : Vanishes x (∑ i ∈ s, f i) a := by
  intro d t
  rw [map_sum,coeff_sum] at t
  obtain ⟨i,m,e⟩ := exists_ne_zero_of_sum_ne_zero t
  exact h i m _ e

theorem vanish_prod {I : Type*} (s : Finset I) (f : I → Test n) (v : I → ℕ)
    (h : ∀ i, Vanishes x (f i) (v i)) :
    Vanishes x (∏ i ∈ s, f i) (∑ i ∈ s, v i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact trivial_order _ _
  | @insert i s u ih => rw [sum_insert u, prod_insert u]; exact (h i).mul ih

theorem Vanishes.pay_le (h : Vanishes x p a) {d : Fin n →₀ ℕ}
    (t : (shift x p).coeff d ≠ 0) : pay (Finsupp.degree d) ≤ pay a :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) (h d t)

end Mettapedia.Combinatorics.WitnessRigidity.Jet
