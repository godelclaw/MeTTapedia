import Mettapedia.Combinatorics.WitnessRigidity.TensorStable

/-!
# The order budget is sufficient for every test
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Tensor
open Finset MvPolynomial
open scoped Classical
open Jet Mass

variable {n k : ℕ}

theorem total_order {p : Test n} (z : p ≠ 0) :
    3 * (∑ x, ord p x) ≤ 3^n * p.totalDegree := by
  induction n with
  | zero =>
    have e (x : Point 0) : ord p x = 0 := by
      obtain ⟨d,_,l⟩ := least z x
      have u : d = 0 := by ext i;exact Fin.elim0 i
      rw [u,map_zero] at l
      exact l.symm
    rw [Fintype.sum_unique,e,mul_zero]
    exact Nat.zero_le _
  | succ n ih =>
    have t := ih (leading z)
    have w (x : Point n) : ∑ i : F, ord p (Fin.cons i x) ≤
        3 * ord (lead p) x + head p := by
      obtain ⟨a,b,c⟩ := Mass.one z x
      have u := sum_le_sum (s := univ) (fun i _ => c i)
      rw [sum_add_distrib,sum_const,card_univ,size,smul_eq_mul] at u
      exact u.trans (Nat.add_le_add_left b _)
    rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n+1) => F) (ord p),
      Fintype.sum_prod_type_right]
    have s := sum_le_sum (s := univ) (fun x _ => w x)
    rw [sum_add_distrib,← mul_sum,sum_const,card_univ,
      show Fintype.card (Point n) = 3^n by simp [Point],smul_eq_mul] at s
    refine (Nat.mul_le_mul_left 3 s).trans ?_
    have l := Nat.mul_le_mul_left (3^n) (degree_le z)
    rw [pow_succ]
    nlinarith

theorem sufficient {μ : Point n → ℚ} {a : ℚ} (h : Returns μ a) : Funds μ a :=
  fun p z => h _ (ord p) (total_order z)

theorem by_size {Y : Type*} {f : Point n → Y} {a : ℚ} (h : Returns (share f) a) :
    Supports f a := ⟨_,fun _ => (share_pos _ _).le,exhaust f,sufficient h⟩

end Mettapedia.Combinatorics.WitnessRigidity.Tensor
