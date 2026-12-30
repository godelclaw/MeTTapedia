import Mettapedia.Combinatorics.WitnessRigidity.ArraySpreadRoots

/-!
# A uniform asymptotic lower bound without convergence of the row count
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArraySpread
open Finset Module
open scoped Classical

noncomputable section

variable {I J K : Type} {S T U V W X Y : Finset J} {i j : I} {x y : J}
variable {d n m t k r a b h l q p u v s : ℕ} {G H A B : Finset I} {Z F : I → Finset J}


open Real Filter Topology
variable {x y a c α β D C : ℝ} {M N W : ℕ → ℕ} {X Y : ℕ → ℝ}


def ratio (n u : ℕ) : ℝ := (n:ℝ)/u

def intensity (n u : ℕ) : ℝ := log n / (ratio n u * log (ratio n u))

def density (n m u : ℕ) : ℝ := (m:ℝ) / (ratio n u)^2

/-- Uniform in the family and the size of its ground set. -/
theorem eventual (ha : 0 ≤ α) (h : C < curve α) :
    ∃ B : ℝ, ∀ n m u : ℕ, 0 < n → 0 < u → B < ratio n u →
      α ≤ intensity n u → Demand n m u → C < density n m u := by
  by_cases hc : C < 1
  · refine ⟨0,fun _ _ _ _ hw hx _ hd => hc.trans_le (hd.baseline hw hx ?_)⟩
    exact div_mul_cancel₀ _ (by positivity)
  have hc' := le_of_not_gt hc
  obtain ⟨p,β,hp,hb,hb',ht⟩ := strict_test hc' ha h
  obtain ⟨B,hB⟩ := eventually_atTop.1 (((eventually_gt_atTop C).and
    (tendsto_log_atTop.eventually_ge_atTop 1)).and ((cost_limit p C β).eventually
      (gt_mem_nhds hb')))
  refine ⟨B,?_⟩
  intro n m u hn hw hx hi hd
  obtain ⟨⟨hc'',hl⟩,hs⟩ := hB _ hx.le
  by_contra! hm
  have he : ratio n u * u = n := div_mul_cancel₀ _ (by positivity)
  have hh := sufficient hn hw he (by linarith) hc'' (by linarith) hl hm hb hp
    (le_trans (le_of_lt hs) hi) hd.paid
  exact ht.not_ge (extend_test hp (by unfold density; positivity) hc' hm hh)

theorem sequence (ha : 0 ≤ α) (h : C < curve α)
    (hx : Tendsto (fun i => ratio (N i) (W i)) atTop atTop)
    (hl : Tendsto (fun i => intensity (N i) (W i)) atTop (𝓝 α))
    (hf : ∀ᶠ i in atTop, 0 < N i ∧ 0 < W i ∧ Demand (N i) (M i) (W i)) :
    ∀ᶠ i in atTop, C < density (N i) (M i) (W i) := by
  have hh : ∃ β : ℝ, 0 ≤ β ∧ C < curve β ∧
      ∀ᶠ i in atTop, β ≤ intensity (N i) (W i) := by
    rcases lt_or_ge C 1 with hc|hc
    · refine ⟨0,le_rfl,hc.trans_le (curve_ge _),?_⟩
      filter_upwards [hf,hx.eventually_gt_atTop 1] with i hi hx'
      have hn : (1:ℝ) ≤ N i := by exact_mod_cast hi.1
      exact div_nonneg (log_nonneg hn) (mul_nonneg (by linarith) (log_nonneg hx'.le))
    have hh := (below hc).mp h
    have hc' : 0 ≤ C^2-C := by nlinarith
    obtain ⟨β,hb,hb'⟩ := exists_between ((Real.sqrt_lt hc' ha).mpr (by linarith))
    have hb'' := (Real.sqrt_nonneg _).trans hb.le
    have he := (Real.sqrt_lt hc' hb'').mp hb
    exact ⟨β,hb'',(below hc).mpr (by linarith),(hl.eventually (lt_mem_nhds hb')).mono
      fun _ h' => le_of_lt h'⟩
  obtain ⟨β,hb,hh,hβ⟩ := hh
  obtain ⟨B,hB⟩ := eventual hb hh
  filter_upwards [hf,hx.eventually_gt_atTop B,hβ] with i hi hx' hβ'
  exact hB _ _ _ hi.1 hi.2.1 hx' hβ' hi.2.2

end

end Mettapedia.Combinatorics.WitnessRigidity.ArraySpread
