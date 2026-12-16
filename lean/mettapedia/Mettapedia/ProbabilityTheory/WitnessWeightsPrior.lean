import Mettapedia.ProbabilityTheory.WitnessWeights
import Mettapedia.ProbabilityTheory.WitnessWeightsBounds

/-! Independent Bernoulli priors and bounds for a fixed posterior. -/
namespace Mettapedia.ProbabilityTheory.WitnessWeights
open Finset
variable {n : ℕ}

noncomputable section

def Full (p : Fin n → ℝ) : Prop := ∀ i, 0 < p i ∧ p i < 1

def toOdds (p : Fin n → ℝ) (i : Fin n) : ℝ := p i / (1 - p i)

def toPrior (z : Fin n → ℝ) (i : Fin n) : ℝ := z i / (z i + 1)

def bernoulliMass (p : Fin n → ℝ) (f : World n → ℕ) :=
  ∑ x, (f x : ℝ) * ∏ i, if x i then p i else 1 - p i

def conditioned (P : Profile n) (p : Fin n → ℝ) (f : World n → ℕ) :=
  bernoulliMass p (yes P f) / bernoulliMass p f

theorem toPrior_full {z : Fin n → ℝ} (hz : ∀ i, 0 < z i) : Full (toPrior z) := by
  intro i
  have h := hz i
  unfold toPrior
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩

theorem toOdds_toPrior {z : Fin n → ℝ} (hz : ∀ i, 0 < z i) : toOdds (toPrior z) = z := by
  funext i
  unfold toOdds toPrior
  have h : 0 < z i + 1 := by have := hz i; positivity
  rw [show 1 - z i / (z i + 1) = 1 / (z i + 1) by field_simp; ring]
  field_simp

theorem conditioned_eq (P : Profile n) {p : Fin n → ℝ} (hp : Full p) (f : World n → ℕ) :
    conditioned P p f = posterior P (toOdds p) f := by
  have h (i) := sub_pos.mpr (hp i).2
  have m (g : World n → ℕ) :
      bernoulliMass p g = (∏ i, (1 - p i)) * mass (toOdds p) g := by
    unfold bernoulliMass mass
    rw [mul_sum]
    apply sum_congr rfl
    intro x _
    rw [mul_left_comm _ (g x : ℝ),weight,← prod_mul_distrib]
    congr 1
    apply prod_congr rfl
    intro i _
    cases x i <;> simp [toOdds,mul_div_cancel₀ _ (h i).ne']
  have pos : 0 < ∏ i, (1 - p i) := prod_pos fun i _ => h i
  rw [conditioned,m,m,mul_div_mul_left _ _ pos.ne']
  rfl

theorem bernoulli_iff_split {P : Profile n} (hv : Valid P) :
    (∀ p, Full p → conditioned P p (live P) = conditioned P p P.m) ↔ ∃ s, Split P s := by
  rw [← safe_iff_split hv]
  constructor
  · intro h z hz
    have e := h _ (toPrior_full hz)
    rwa [conditioned_eq _ (toPrior_full hz),conditioned_eq _ (toPrior_full hz),
      toOdds_toPrior hz] at e
  · intro h p hp
    rw [conditioned_eq _ hp,conditioned_eq _ hp]
    exact h _ fun i => div_pos (hp i).1 (sub_pos.mpr (hp i).2)

/-- A bound only across pairs on opposite sides of the query suffices. -/
theorem posterior_bounds {P : Profile n} (hv : Valid P)
    {z : Fin n → ℝ} (hz : ∀ i, 0 < z i) {R : ℝ} (hr : 1 ≤ R)
    (hf : ∀ x y, P.m x ≠ 0 → P.m y ≠ 0 → P.q x ≠ P.q y → (P.m x : ℝ) ≤ R * P.m y) :
    lower R (posterior P z (live P)) ≤ posterior P z P.m ∧
      posterior P z P.m ≤ upper R (posterior P z (live P)) := by
  let u := fun x => (yes P (live P) x : ℝ) * weight z x
  let v := fun x => if P.q x then (0 : ℝ) else (live P x : ℝ) * weight z x
  let f := fun x => (P.m x : ℝ)
  have hw (x) : 0 < weight z x := prod_pos fun i _ => pow_pos (hz i) _
  have hu (x) : 0 ≤ u x := mul_nonneg (Nat.cast_nonneg _) (hw x).le
  have hv' (x) : 0 ≤ v x := by
    unfold v
    split
    · exact le_rfl
    · exact mul_nonneg (Nat.cast_nonneg _) (hw x).le
  have hvu (x) : u x + v x = (live P x : ℝ) * weight z x := by
    cases hx : P.q x <;> simp [u,v,yes,hx]
  have e : (∑ x, u x) + ∑ x, v x = mass z (live P) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => hvu x
  have e' : (∑ x, u x * f x) + ∑ x, v x * f x = mass z P.m := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    rw [← add_mul,hvu]
    by_cases h : P.m x = 0 <;> simp [live,h,f,mul_comm]
  have eu : (∑ x, u x * f x) = mass z (yes P P.m) := by
    apply sum_congr rfl
    intro x _
    cases hq : P.q x <;> by_cases h : P.m x = 0 <;> simp [u,yes,live,f,h,hq,mul_comm]
  have hpair (x y) (hx : u x ≠ 0) (hy : v y ≠ 0) :
      f x ≤ R*f y ∧ f y ≤ R*f x := by
    have mx : P.m x ≠ 0 := by intro h; simp [u,live,yes,h] at hx
    have my : P.m y ≠ 0 := by intro h; simp [v,live,h] at hy
    have hq : P.q x ≠ P.q y := by
      intro h
      cases h' : P.q y
      · simp [u,yes,h,h'] at hx
      · simp [v,h'] at hy
    exact ⟨hf x y mx my hq,hf y x my mx hq.symm⟩
  have res := reweight_bounds u v f R hu hv' (e.symm ▸ mass_pos (live_valid hv) hz)
    (e'.symm ▸ mass_pos hv hz) hr hpair
  dsimp only at res
  rw [e,e',eu] at res
  exact res

end
end Mettapedia.ProbabilityTheory.WitnessWeights
