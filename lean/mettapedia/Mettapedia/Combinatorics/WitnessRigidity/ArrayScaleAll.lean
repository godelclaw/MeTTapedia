import Mettapedia.Combinatorics.WitnessRigidity.ArrayScaleDense

/-!
# A uniform law for the optimal number of rows without a limit assumption on intensity
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayScale
open Finset
open scoped Classical

noncomputable section

open ArrayDesign ArrayPlane ArrayAssembly ArraySpread Real Filter Topology
open TwoFamilies (arrayMinimum pairMinimum)

variable {b r l n p d s m w u k t v : ℕ}
variable {x y z a c h C X α β ε δ : ℝ} {M N W : ℕ → ℕ}

variable (hx : Tendsto (fun i => ratio (N i) (W i)) atTop atTop)
    (hf : ∀ᶠ i in atTop, 2 ≤ N i ∧ 2 ≤ W i)



include hx hf

theorem dense_relative (hl : Tendsto (fun i => intensity (N i) (W i)) atTop atTop) :
    Tendsto (fun i => optimum (N i) (W i) / forecast (N i) (W i)) atTop (𝓝 1) := by
  have ht := ((tendsto_const_nhds (x := (2:ℝ))).div_atTop hl).add_const 1
  rw [zero_add] at ht
  have hu : Tendsto (fun i => forecast (N i) (W i)/intensity (N i) (W i)) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
    · filter_upwards [hf,hx.eventually_gt_atTop 1,hl.eventually_gt_atTop 0]
        with i hi hq ha
      exact (one_le_div ha).mpr (sandwich_forecast hi.1 hi.2 hq).1
    filter_upwards [hf,hx.eventually_gt_atTop 1,hl.eventually_gt_atTop 0]
      with i hi hq ha
    rw [div_le_iff₀ ha,add_mul,div_mul_cancel₀ _ ha.ne',one_mul]
    exact (sandwich_forecast hi.1 hi.2 hq).2
  have hd := (dense hx hf hl).div hu one_ne_zero
  rw [div_one] at hd
  refine hd.congr' ?_
  filter_upwards [hl.eventually_gt_atTop 0] with i hi
  exact div_div_div_cancel_right₀ hi.ne' _ _

theorem uniform :
    Tendsto (fun i => optimum (N i) (W i) / forecast (N i) (W i)) atTop (𝓝 1) := by
  refine tendsto_of_subseq_tendsto fun f h => ?_
  let a := fun i => intensity (N (f i)) (W (f i))
  have hq : Tendsto (fun i => ratio (N (f i)) (W (f i))) atTop atTop := hx.comp h
  have hu : ∀ᶠ i in atTop, 2 ≤ N (f i) ∧ 2 ≤ W (f i) := h.eventually hf
  by_cases ha : Tendsto a atTop atTop
  · exact ⟨id,dense_relative (N := N ∘ f) (W := W ∘ f) hq hu ha⟩
  rw [tendsto_atTop] at ha
  obtain ⟨B,hB⟩ := not_forall.mp ha
  have hh : ∃ᶠ i in atTop, a i ∈ Set.Icc 0 B := by
    have hh' : ∃ᶠ i in atTop, ¬ B ≤ a i := not_eventually.mp hB
    exact ((hh'.and_eventually hu).and_eventually (hq.eventually_gt_atTop 1)).mono
      fun _ hh => ⟨intensity_ge hh.1.2.1 hh.2,(lt_of_not_ge hh.1.1).le⟩
  obtain ⟨α,hα,g,hg,hl⟩ := isCompact_Icc.tendsto_subseq' hh
  refine ⟨g,?_⟩
  rcases hα.1.eq_or_lt with he|he
  · subst α
    exact sparse_relative (N := N ∘ f ∘ g) (W := W ∘ f ∘ g) (hq.comp hg.tendsto_atTop)
      (hg.tendsto_atTop.eventually hu) hl
  exact middle_relative (N := N ∘ f ∘ g) (W := W ∘ f ∘ g) (hq.comp hg.tendsto_atTop)
    (hg.tendsto_atTop.eventually hu) he hl

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayScale
