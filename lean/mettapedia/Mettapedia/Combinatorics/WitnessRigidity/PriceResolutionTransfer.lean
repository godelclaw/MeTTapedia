import Mettapedia.Combinatorics.WitnessRigidity.PriceResolutionLoss

/-!
# Price comparison groups give a lower bound at every sufficiently large length
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PriceResolution
open Finset Priced SpokeFit TropicalMenu PatternRate
open scoped Classical

open Filter Topology
variable {I W X : Type*} {R : W → X → Prop} {p : W → X → ℝ}
  {w : I → W} {x : I → X} {δ : ℝ} {n m k : ℕ}
variable [Fintype W] {b : ℝ}
variable {γ : ℝ} {a : ∀ i : ℕ, (Fin i → W) → (Fin i → X) → ℝ}

noncomputable def counts (R : W → X → Prop)
    (a : ∀ i : ℕ, (Fin i → W) → (Fin i → X) → ℝ) (i : ℕ) :=
  width (repeatTest R i) (a i) univ

/-- At each positive resolution, a schedule of group counts with rate γ
preserves the strict comparisons visible at that resolution. -/
def Groups (R : W → X → Prop) (p : W → X → ℝ)
    (a : ∀ i : ℕ, (Fin i → W) → (Fin i → X) → ℝ) (γ : ℝ) :=
  ∀ δ : ℝ, 0 < δ → ∃ k : ℕ → ℕ, Tendsto (root k) atTop (𝓝 γ) ∧
    ∀ᶠ i in atTop, ∃ c : (Fin i → W) → Fin (k i),
      Preserves (repeatTest R i) (total p i) (a i) δ c

theorem root_bound {s t k : ℕ → ℕ} {i : ℕ} (h : s i ≤ k i * t i) :
    root s i ≤ root t i * root k i := by
  have cmp : (s i : ℝ) ≤ t i * (k i : ℝ) := by
    rw [mul_comm]
    exact_mod_cast h
  have u := Real.rpow_le_rpow (by positivity) cmp (by positivity : 0 ≤ (i : ℝ)⁻¹)
  rwa [Real.mul_rpow (by positivity) (by positivity)] at u

theorem Groups.lower (g : Groups R p a γ) (pos : 0 < γ) (e : Envelope (copies R p) b)
    {l : ℝ} (lt : l < b / γ) : ∀ᶠ i in atTop, l < root (counts R a) i := by
  obtain ⟨δ,c,h,f,lc,_⟩ := approach e ((lt_div_iff₀ pos).mp lt)
  obtain ⟨k,lim,ok⟩ := g δ h
  have low := (tendsto_order.mp (f.2.2.div lim pos.ne')).1 l ((lt_div_iff₀ pos).mpr lc)
  filter_upwards [ok,low,(tendsto_order.mp lim).1 0 pos] with i u v pk
  obtain ⟨_,m⟩ := u
  apply lt_of_lt_of_le v
  apply (div_le_iff₀ pk).mpr
  apply root_bound
  simpa only [robust,counts,Fintype.card_fin] using m.loss

theorem Groups.limit (g : Groups R p a 1) (e : Envelope (copies R p) b)
    (up : ∀ i : ℕ, 0 < i → counts R a i ≤ tropical R p i) :
    Envelope (counts R a) b := by
  have le (i : ℕ) (hi : 0 < i) : (counts R a i : ℝ) ≤ b^i :=
    (Nat.cast_le.mpr (up i hi)).trans (tropical_le e hi)
  refine ⟨e.1,le,tendsto_order.mpr ⟨fun l hl => g.lower one_pos e (by simpa using hl),?_⟩⟩
  intro l hl
  filter_upwards [eventually_gt_atTop 0] with i hi
  have u := Real.rpow_le_rpow (Nat.cast_nonneg _) (le i hi) (by positivity : 0 ≤ (i : ℝ)⁻¹)
  rw [Real.pow_rpow_inv_natCast e.1 hi.ne'] at u
  exact u.trans_lt hl

end Mettapedia.Combinatorics.WitnessRigidity.PriceResolution
