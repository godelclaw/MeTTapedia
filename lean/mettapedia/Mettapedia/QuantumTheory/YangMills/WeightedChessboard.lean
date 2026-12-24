import Mettapedia.QuantumTheory.YangMills.NestedChessboard
import Mettapedia.ProbabilityTheory.SparseExponentialSources

/-!
# Weighted tests on translated nested tilings

A test can miss some placements of the tiling. Use the same placement
at every size. In any one placement we only require estimates for tests
on disjoint tiles. The weighted estimate loses a factor of two once
if each test fits at least half the placements.
-/

set_option autoImplicit false
noncomputable section

open Finset MeasureTheory
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.WilsonReflectionPositivity.Chessboard.Grid

open Mettapedia.ProbabilityTheory.FiniteExponentialSources

variable {I T : Type*} [Fintype I] [Fintype T] [Nonempty T]
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]

/-- At each translation, the fractional mass of all fitted tiles
containing any given site is at most one. Repeated tiles are allowed. -/
theorem weighted {α : Type*} (A : T → I → Finset α) (fit : I → T → Bool) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (hf : ∀ i, Fintype.card T ≤ 2 * (univ.filter (fun t => fit i t)).card)
    (hne : ∀ t i, fit i t → (A t i).Nonempty)
    (hn : ∀ t i, fit i t → ∀ j, fit j t → ¬Disjoint (A t i) (A t j) →
      A t i ⊆ A t j ∨ A t j ⊆ A t i)
    (hc : ∀ t x, ∑ i ∈ univ.filter (fun i => fit i t ∧ x ∈ A t i), w i ≤ 1)
    (f : I → Ω → ℝ) (hcont : ∀ i, Continuous (f i))
    (htest : ∀ t (s : Finset I), (∀ i ∈ s, fit i t) →
      (s : Set I).PairwiseDisjoint (A t) →
      (∫ x, Real.exp (∑ i ∈ s, f i x) ∂μ) ≤ 1) :
    (∫ x, Real.exp (∑ i, w i / 2 * f i x) ∂μ) ≤ 1 := by
  let eligible := fun s : Finset I =>
    ∃ t, (∀ i ∈ s, fit i t) ∧ (s : Set I).PairwiseDisjoint (A t)
  refine source_of_selection μ f hcont eligible ?_ (fun s he => ?_)
  · intro g
    obtain ⟨t,ht⟩ := translate fit (fun i => w i * max (g i) 0)
      (fun i => mul_nonneg (hw i) (le_max_right ..)) hf
    let r := univ.filter (fun i => fit i t ∧ 0 ≤ g i)
    have hfit (i : I) (hi : i ∈ r) : fit i t := (mem_filter.mp hi).2.1
    have hr : ∑ i, w i / 2 * g i ≤ ∑ i ∈ r, w i * g i := by
      have hh (i : I) : (if fit i t then w i * max (g i) 0 else 0) =
          if fit i t ∧ 0 ≤ g i then w i * g i else 0 := by
        by_cases h : 0 ≤ g i
        · simp [h]
        · simp [max_eq_right (not_le.mp h).le,h]
      simp_rw [hh] at ht
      rw [← sum_filter] at ht
      have he : ∑ i, w i / 2 * g i ≤ (∑ i, w i * max (g i) 0) / 2 := by
        rw [sum_div]
        refine sum_le_sum fun i _ => ?_
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_max_left ..) (hw _)) (by norm_num)
      exact he.trans ((div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr (by rw [mul_comm]; exact ht))
    have hrw (i : I) (_ : i ∈ r) := hw i
    have hd := laminar (A t) hrw (fun i hi => hne t i (hfit i hi))
      (fun i hi j hj => hn t i (hfit i hi) j (hfit j hj)) (fun x =>
        le_trans (sum_le_sum_of_subset_of_nonneg
          (fun i hi => mem_filter.mpr ⟨mem_univ i,hfit i (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩)
          (fun i _ _ => hw i)) (hc t x))
    obtain ⟨s,hs,hp,hg⟩ := select hd (fun _ _ h => fun e => h e.symm) hrw g
    refine ⟨s, ⟨t,fun i hi => hfit i (hs hi),?_⟩, hr.trans hg⟩
    exact fun _ hi _ hj h => not_not.mp (hp hi hj h)
  · obtain ⟨t,hf',hp⟩ := he
    exact htest t s hf' hp

open Mettapedia.QuantumTheory.YangMills.WilsonReflectionPositivity.Lattice

/-- For positive tests the translates forming a single orientation
class have to be controlled at a higher power. The classes can have
different sizes. Here tests include the exponential of minus the price. -/
theorem repeated_of_frames {d n L : ℕ} (f : Test d Ω)
    (hp : ∀ i : Site d n, ∀ x, 0 < f (tile L i) x)
    (hc : ∀ i : Site d n, Continuous (f (tile L i)))
    (frame : Site d n → T)
    (h : ∀ t, (∫ x, ∏ i ∈ univ.filter (fun i => frame i = t),
       (f (tile L i) x) ^ Fintype.card T ∂μ) ≤ 1) :
    Repeated (fun g => ∫ x, g x ∂μ) n L f 0 := by
  let m := (Fintype.card T:ℝ)
  let g (i : Site d n) (x : Ω) := m * Real.log (f (tile L i) x)
  let A (t : T) := univ.filter (fun i => frame i = t)
  have hm : 0 < m := by unfold m; positivity
  have he (i : Site d n) (x : Ω) : m⁻¹ * g i x = Real.log (f (tile L i) x) := by
    exact inv_mul_cancel_left₀ hm.ne' _
  unfold Repeated joint
  rw [mul_zero,Real.exp_zero]
  have hid (x : Ω) : (∏ i : Site d n, f (tile L i) x) =
      Real.exp (∑ i : Site d n, m⁻¹ * g i x) := by
    simp only [he, Real.exp_sum, Real.exp_log (hp _ _)]
  simp_rw [hid]
  refine source_of_selection μ g
    (fun i => continuous_const.mul ((hc i).log fun x => (hp i x).ne'))
    (fun s => ∃ t, s = A t) ?_ ?_
  · intro a
    let z := fun t => ∑ i ∈ A t, a i
    obtain ⟨t,_,ht⟩ := exists_max_image univ z univ_nonempty
    refine ⟨A t,⟨t,rfl⟩,?_⟩
    rw [← mul_sum, inv_mul_le_iff₀ hm]
    have hsum : ∑ t, z t = ∑ i, a i := by
      simp only [z, A, sum_filter]
      rw [sum_comm]
      simp
    rw [← hsum]
    simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum ht
  · rintro s ⟨t,rfl⟩
    simp only [Real.exp_sum, g, m, Real.exp_nat_mul, Real.exp_log (hp _ _)]
    exact h t

end Mettapedia.QuantumTheory.YangMills.WilsonReflectionPositivity.Chessboard.Grid
