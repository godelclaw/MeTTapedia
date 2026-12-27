import Mettapedia.Combinatorics.WitnessRigidity.PriceResolutionTransfer

/-!
# The number of unit intervals needed to cover the charges controls rate loss
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PriceResolution
open Finset Priced SpokeFit TropicalMenu PatternRate
open scoped Classical

open Filter Topology
variable {I W X : Type*} {R : W → X → Prop} {p : W → X → ℝ}
  {w : I → W} {x : I → X} {δ : ℝ} {n m k : ℕ}
variable [Fintype W] {b : ℝ}
variable {γ : ℝ} {a : ∀ i : ℕ, (Fin i → W) → (Fin i → X) → ℝ}
variable {u : ∀ i : ℕ, (Fin i → W) → ℝ} {v : ∀ i : ℕ, (Fin i → X) → ℝ}

def Intervals (u : ∀ i : ℕ, (Fin i → W) → ℝ) (γ : ℝ) :=
  ∃ k : ℕ → ℕ, Tendsto (root k) atTop (𝓝 γ) ∧
    ∀ᶠ i in atTop, ∃ (c : (Fin i → W) → Fin (k i)) (s : Fin (k i) → ℝ),
      ∀ w, s (c w) ≤ u i w ∧ u i w ≤ s (c w) + 1

noncomputable def adjust (p : W → X → ℝ) (u : ∀ i : ℕ, (Fin i → W) → ℝ)
    (v : ∀ i : ℕ, (Fin i → X) → ℝ) (i : ℕ) (w : Fin i → W) (x : Fin i → X) :=
  total p i w x + u i w + v i x

theorem fixed_factor {k : ℕ → ℕ} (e : Tendsto (root k) atTop (𝓝 γ)) {d : ℕ} (hd : 0 < d) :
    Tendsto (root (fun i => k i * d)) atTop (𝓝 γ) := by
  have pos : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have u : Tendsto (fun n : ℕ => Real.log d * (n : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (Real.log d)
  have f : Tendsto (root (fun _ => d)) atTop (𝓝 1) := by
    unfold root
    simpa only [Function.comp_def,Real.exp_zero,Real.rpow_def_of_pos pos] using
      (Real.continuous_exp.tendsto 0).comp u
  unfold root at *
  simpa only [Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    mul_one] using e.mul f

omit [Fintype W] in
theorem Intervals.groups (e : Intervals u γ) :
    Groups R p (adjust p u v) γ := by
  intro δ pos
  obtain ⟨k,lim,bound⟩ := e
  obtain ⟨d,h⟩ := exists_nat_gt (1/δ)
  refine ⟨fun i => k i * (d+1),fixed_factor lim (Nat.succ_pos d),?_⟩
  filter_upwards [bound] with i hi
  obtain ⟨c,s,cover⟩ := hi
  obtain ⟨t,tie⟩ := bucket (k := d) (fun w => u i w - s (c w)) pos 0
    (fun w => by
      have l := (div_lt_iff₀ pos).mp h
      constructor <;> linarith [(cover w).1,(cover w).2])
  refine ⟨fun w => finProdFinEquiv (c w,t w),offsets ?_⟩
  intro a b eq
  have pair : (c a,t a) = (c b,t b) := finProdFinEquiv.injective eq
  obtain ⟨f,g⟩ := Prod.mk.inj pair
  have le := tie a b g
  rw [f] at le
  linarith

theorem upper (R : W → X → Prop) (p : W → X → ℝ)
    (u : ∀ i : ℕ, (Fin i → W) → ℝ) (v : ∀ i : ℕ, (Fin i → X) → ℝ) (i : ℕ) :
    counts R (adjust p u v) i ≤ tropical R p i := by
  have up : counts R (adjust p u v) i ≤ rank (repeatTest R i) (adjust p u v i) := base_bound
  exact up.trans_eq (TropicalMenu.offsets (p := total p i) (u i) (v i))

theorem Intervals.invariant (h : Intervals u 1) (e : Envelope (copies R p) b) :
    Envelope (counts R (adjust p u v)) b :=
  h.groups.limit e (fun i _ => upper R p u v i)

end Mettapedia.Combinatorics.WitnessRigidity.PriceResolution
