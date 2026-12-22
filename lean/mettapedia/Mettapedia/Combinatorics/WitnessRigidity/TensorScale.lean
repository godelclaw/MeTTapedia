import Mettapedia.Combinatorics.WitnessRigidity.TensorTrial

/-!
# Clear finite rational demands to exact integer counts
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Tensor
open Finset MvPolynomial
open scoped Classical
open Jet Mass

variable {n k : ℕ}

variable {I : Type*}

theorem integer {r : ℚ} (h : 0 ≤ r) {D : ℕ} (a : r.den ∣ D) :
    ∃ z : ℕ, (z : ℚ) = D * r := by
  obtain ⟨k,rfl⟩ := a
  refine ⟨r.num.toNat * k,?_⟩
  have b : (r.num.toNat : ℚ) = (r.num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr h)
  rw [Nat.cast_mul,b,Nat.cast_mul,mul_comm _ r,← mul_assoc,Rat.mul_den_eq_num]

theorem scale (s : Finset I) (w : I → ℚ) (u : ∀ i, 0 ≤ w i) :
    ∃ D : ℕ, 0 < D ∧ ∃ c : I → ℕ, ∀ i ∈ s, (c i : ℚ) = D * w i := by
  let d := fun i => (w i).den
  let D := ∏ i ∈ s, d i
  have h (i : I) : ∃ c : ℕ, i ∈ s → (c : ℚ) = D * w i := by
    by_cases v : i ∈ s
    · obtain ⟨c,e⟩ := integer (u i) (dvd_prod_of_mem d v)
      exact ⟨c,fun _ => e⟩
    exact ⟨0,fun j => (v j).elim⟩
  choose c e using h
  exact ⟨D,prod_pos (fun _ _ => Rat.den_pos _),c,e⟩

theorem clear (s : Finset I) (w : I → ℚ) (u : ∀ i, 0 ≤ w i) (t : Trial n) :
    ∃ D : ℕ, 0 < D ∧ ∃ (c : I → ℕ) (d : Point n → ℕ),
      (∀ i ∈ s, c i * t.cost = D * w i) ∧ (∀ x, d x * t.cost = D * t.load x) := by
  obtain ⟨A,a,r,g⟩ := scale s (fun i => w i / t.cost)
    (fun i => div_nonneg (u i) t.cost_pos.le)
  obtain ⟨B,b,v,l⟩ := scale univ (fun x => t.load x / t.cost)
    (fun x => div_nonneg (t.load_pos x).le t.cost_pos.le)
  refine ⟨A*B,Nat.mul_pos a b,fun i => B*r i,fun x => A*v x,?_,?_⟩
  · intro i j
    rw [Nat.cast_mul,Nat.cast_mul,g i j,mul_assoc,mul_assoc,div_mul_cancel₀ _ t.cost_pos.ne']
    ring
  intro x
  rw [Nat.cast_mul,Nat.cast_mul,l x (mem_univ _),mul_assoc,mul_assoc,
    div_mul_cancel₀ _ t.cost_pos.ne']
  ring

end Mettapedia.Combinatorics.WitnessRigidity.Tensor
