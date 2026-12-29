import Mettapedia.Combinatorics.WitnessRigidity.FiniteCouplingOrder

/-!
# Attainment of the upper tail bound at a quantile
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiniteCoupling
open Finset Real Concentration ReadProduct
open scoped Classical BigOperators

noncomputable section

variable {X I : Type*} [Fintype X] {f : X → ℝ} {a : ℝ} {P Q : X → Prop}

variable [Nonempty X]

theorem Quantile.attained (h : Quantile P f a) :
    ∃ σ : Equiv.Perm X, selected P f σ = tail P f a := by
  obtain ⟨σ,hσ⟩ := h.sort
  have he (x : X) :
      hit (P x) * f (σ x) = hit (P x) * a + max (f (σ x) - a) 0 := by
    by_cases hp : P x
    · rw [hit_true hp,one_mul,one_mul,max_eq_left (sub_nonneg.mpr ((hσ x).2 hp))]
      ring
    have hh := le_of_not_gt (mt (hσ x).1 hp)
    rw [hit_false hp,zero_mul,zero_mul,max_eq_right (sub_nonpos.mpr hh),add_zero]
  refine ⟨σ,?_⟩
  simp_rw [selected,he]
  rw [expect_add_distrib,← expect_mul]
  exact congrArg (_ + ·) (Fintype.expect_equiv σ
    (fun x => max (f (σ x) - a) 0) (fun x => max (f x-a) 0) (fun x => rfl))

/-- For nonnegative integer scores the zero event can be placed over the
whole upper tail above one, provided it has enough mass. The remaining
capacity contributes one per point until the positive scores run out. -/
theorem first_two (g : X → ℕ)
    (h : prob (fun x => 1 < g x) ≤ prob (fun x => g x = 0)) :
    let m := 𝔼 x, (g x : ℝ)
    let e := prob (fun x => g x = 0)
    ∃ σ : Equiv.Perm X, selected (fun x => g x = 0) (fun x => g x) σ =
      min m (m-1+2*e) := by
  let P := fun x => g x = 0
  let f := fun x => (g x : ℝ)
  let m := 𝔼 x, f x
  let e := prob P
  have h₀ : tail P f 0 = m := by
    simp [tail,f,m]
  have h₁ : tail P f 1 = m - 1 + 2*e := by
    have he (x : X) : max (f x - 1) 0 = f x - 1 + hit (P x) := by
      by_cases hg : g x = 0
      · simp [P,f,hg]
      have hh : 1 ≤ f x := by unfold f;exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hg)
      rw [max_eq_left (sub_nonneg.mpr hh),hit_false (show ¬ P x from hg),add_zero]
    simp_rw [tail,he]
    rw [expect_add_distrib,expect_sub_distrib,Fintype.expect_const]
    change e * 1 + (m - 1 + e) = _
    ring
  change ∃ σ, selected P f σ = min m (m-1+2*e)
  by_cases hh : prob P ≤ prob (fun x => 1 ≤ f x)
  · have hh' : Quantile P f 1 := by
      refine ⟨?_,hh⟩
      simpa only [f,Nat.one_lt_cast] using h
    obtain ⟨σ,hσ⟩ := hh'.attained
    refine ⟨σ,?_⟩
    rw [← h₁,← h₀,← hσ,min_eq_right (selected_le _ _ _ _)]
  have hh' : Quantile P f 0 := by
    constructor
    · have he : (fun x => 0 < f x) = (fun x => 1 ≤ f x) := by
        ext x
        simp [f,Nat.one_le_iff_ne_zero,Nat.pos_iff_ne_zero]
      rw [he]
      exact le_of_not_ge hh
    rw [prob_le]
    exact card_le_card (fun x _ => mem_filter.mpr ⟨mem_univ _,Nat.cast_nonneg _⟩)
  obtain ⟨σ,hσ⟩ := hh'.attained
  refine ⟨σ,?_⟩
  rw [← h₁,← h₀,← hσ,min_eq_left (selected_le _ _ _ _)]

end

end Mettapedia.Combinatorics.WitnessRigidity.FiniteCoupling
