import Mettapedia.QuantumTheory.YangMills.SU2WilsonDyadicReserve

/-!
# Local dissipation for the ordered dyadic block

The positive comparison energy pays for the cubic input and an in-plane
Dirichlet form of the masked output simultaneously. An exit from the mask
within a bounded number of translates gives an additional quadratic
estimate. No bound on the output or the observation noise is required.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Finset
open scoped Classical Quaternion

namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonDyadicReserve

open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonCoordinates SU2WilsonBlockPilot
open SU2WilsonAveragedClassical SU2WilsonAveragedPaths SU2WilsonAveragedCurvature
open SU2WilsonAveragedDissipation SU2WilsonBlockIntegration WilsonBlockGauge
open WilsonCovariantEnergy WilsonActionTaylor WilsonWeightedAction SU2WilsonAveragedStability

variable {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) (V : Link 4 n → SU2)
    (P : Finset (Plaquette 4 (doubleIndex n))) (H : Finset (Plaquette 4 n))

private lemma norm_sample_eq (p : Plaquette 4 n) (b : PathIndex) (j : Fin 4) :
    ‖sample U P p b j‖ = if source p b j ∈ P then ‖plaquetteChord U (source p b j)‖ else 0 := by
  rw [sample]
  split
  · apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [plaquetteChord,norm_quaternion_sub_one_sq,norm_quaternion_sub_one_sq,potential_transportedFace]
    rfl
  · exact norm_zero

private lemma to_shared (p : Plaquette 4 n) (b : PathIndex) (j : Fin 4) :
    (‖output V H p‖ - 4 * ‖sample U P p b j‖)^2 ≤ 16 * loss U V P H p := by
  have he := abs_norm_sub_norm_le (output V H p) ((4:ℝ) • sample U P p b j)
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 4)] at he
  exact (sq_le_sq.mpr (he.trans (le_abs_self _))).trans (loss_single U V P H p b j)

lemma scalar_edge (x : Site 4 n) (a : Plane 4) (μ : Fin 4)
    (hμ : μ = a.1.1 ∨ μ = a.1.2) :
    (‖output V H (x,a)‖ - ‖output V H (x+step μ,a)‖)^2 ≤
      32 * (loss U V P H (x,a) + loss U V P H (x+step μ,a)) := by
  have he : ∃ (b : PathIndex) (j : Fin 4), source (x,a) b j = source (x+step μ,a) 0 1 := by
    obtain ⟨j,h,_⟩ := shared_tile U x a μ hμ
    exact ⟨_, j, h⟩
  obtain ⟨b,j,h⟩ := he
  have hf := to_shared U V P H (x,a) b j
  have hg := to_shared U V P H (x+step μ,a) 0 1
  rw [norm_sample_eq,h] at hf
  rw [norm_sample_eq] at hg
  generalize (if source (x+step μ,a) 0 1 ∈ P then
    ‖plaquetteChord U (source (x+step μ,a) 0 1)‖ else 0) = t at hf hg
  linarith only [hf,hg,sq_nonneg (‖output V H (x,a)‖ + ‖output V H (x+step μ,a)‖ - 8*t)]

/-- One step forward in an axis chosen for each plane. -/
def along (μ : Plane 4 → Fin 4) : Equiv.Perm (Plaquette 4 n) where
  toFun p := (p.1 + step (μ p.2),p.2)
  invFun p := (p.1 - step (μ p.2),p.2)
  left_inv p := by simp
  right_inv p := by simp

/-- Energy of the masked chord differences, including edges leaving the mask. -/
def variation (μ : Plane 4 → Fin 4) : ℝ :=
  ∑ p, (‖output V H p‖ - ‖output V H (along μ p)‖)^2

variable (μ : Plane 4 → Fin 4)

lemma variation_le (hμ : ∀ a, μ a = a.1.1 ∨ μ a = a.1.2) :
    variation V H μ ≤ 64 * ∑ p, loss U V P H p := by
  have h := sum_le_sum (s := (univ : Finset (Plaquette 4 n))) (fun p _ => scalar_edge U V P H p.1 p.2 _ (hμ p.2))
  change variation V H μ ≤ ∑ p, 32 * (loss U V P H p + loss U V P H (along μ p)) at h
  rw [← mul_sum, sum_add_distrib, Equiv.sum_comp (along μ) (loss U V P H)] at h
  linarith only [h]

private lemma split_variation {L : Finset (Plaquette 4 n)} (hL : L ⊆ H) :
    variation V H μ ≤ 2 * variation V L μ + 8 * moment V (H \ L) 2 := by
  let f (p : Plaquette 4 n) := ‖output V (H \ L) p‖
  have he (p : Plaquette 4 n) : ‖output V H p‖ = ‖output V L p‖ + f p := by
    by_cases h : p ∈ L
    · simp [f,output,mask,h,hL h]
    · simp [f,output,mask,h]
  have hs : ∑ p, f p ^ 2 = moment V (H \ L) 2 := by
    have hg (p) : f p ^ 2 = if p ∈ H \ L then ‖plaquetteChord V p‖^2 else 0 := by
      by_cases h : p ∈ H \ L <;> simp only [f,output,mask,h] <;> simp
    simp only [hg,← sum_filter,filter_mem_eq_inter,univ_inter,moment]
  have h (p : Plaquette 4 n) :
      (‖output V H p‖ - ‖output V H (along μ p)‖)^2 ≤
        2 * (‖output V L p‖ - ‖output V L (along μ p)‖)^2 +
          4 * (f p ^ 2 + f (along μ p) ^ 2) := by
    rw [he,he]
    linarith only [sq_nonneg ((‖output V L p‖ - ‖output V L (along μ p)‖) -
      (f p - f (along μ p))), sq_nonneg (f p + f (along μ p))]
  have ht := sum_le_sum (s := univ) (fun p _ => h p)
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib,
    Equiv.sum_comp (along μ) (fun p => f p ^ 2), hs] at ht
  unfold variation
  linarith only [ht]

set_option maxRecDepth 4096 in
/-- At the same noise coefficient as the energy comparison, the block pays
an input cubic and a gradient of the full masked output, even at large
output faces. The in-plane axis may be chosen separately in each plane. -/
theorem dissipation (hμ : ∀ a, μ a = a.1.1 ∨ μ a = a.1.2)
    (hp : Neighborhood P H) (hu : Regular U P) :
    energy V H + moment U P 3 + variation V H μ / 4096 ≤
      energy U P + 1049108 * patchNoise U V H := by
  let L := H.filter (fun p => ‖plaquetteChord V p‖ ≤ 1/2^65)
  let R := H \ L
  have hL : L ⊆ H := filter_subset _ _
  have hR : R ⊆ H := sdiff_subset
  have hsmall : Neighborhood P L := fun p h => hp p (hL h)
  have he : energy V L + moment U P 3 + variation V L μ / 2048 ≤
      energy U P + 1049108 * patchNoise U V L := by
    rw [energy_eq V L (fun _ h => (mem_filter.mp h).2),
      energy_eq U P (fun q h => (hu q h).trans (by norm_num))]
    have hl := sum_nonneg (s := univ) (fun p _ => loss_nonneg U V P L p)
    have hc := cubic_balance U V P L (δ := 1/2^72) (by norm_num) hu
    linarith only [local_balance U V P L (Neighborhood.covers P L hsmall) hu,hl,hc,
      moment_nonneg V L 3,variation_le U V P L μ hμ]
  have hr : moment V R 2 ≤ 64 * patchNoise U V R := by
    unfold moment patchNoise
    rw [mul_sum]
    refine sum_le_sum fun p h => ?_
    have ht : 1/2^65 < ‖plaquetteChord V p‖ :=
      lt_of_not_ge (fun hh => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨hR h,hh⟩))
    exact large_output U V P H hp hu p (hR h) ht
  have hs : energy V R + energy V L = energy V H := sum_sdiff hL
  have hn : patchNoise U V R + patchNoise U V L = patchNoise U V H := sum_sdiff hL
  have hv : variation V H μ ≤ 2 * variation V L μ + 8 * moment V R 2 :=
    split_variation V H μ hL
  linarith only [he,hr,hs,hn,hv,(energy_sandwich V R).2,moment_nonneg V R 2]

/-- A one-sided Poincaré estimate on a finite permutation. Only the tested
points must see a zero. The distances may differ, and cycles may wrap. -/
theorem permutation_exit {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι) (f : ι → ℝ)
    (G : Finset ι) (d : ℕ) (hz : ∀ p ∈ G, ∃ k ≤ d, f ((σ ^ k) p) = 0) :
    ∑ p ∈ G, f p ^ 2 ≤ (d : ℝ)^2 * ∑ p, (f p - f (σ p))^2 := by
  let g (p : ι) := (f p - f (σ p))^2
  have he (p : ι) (hp : p ∈ G) :
      f p ^ 2 ≤ (d : ℝ) * ∑ j ∈ range d, g ((σ ^ j) p) := by
    obtain ⟨k,hk,hz'⟩ := hz p hp
    have ht := sum_range_sub' (fun j => f ((σ ^ j) p)) k
    simp only [hz', sub_zero, pow_zero, Equiv.Perm.one_apply] at ht
    have h := sq_sum_le_card_mul_sum_sq (s := range k)
      (f := fun j => f ((σ ^ j) p) - f ((σ ^ (j+1)) p))
    rw [ht,card_range] at h
    refine h.trans (mul_le_mul (by exact_mod_cast hk) ?_
      (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))
    simp only [pow_succ' σ,Equiv.Perm.mul_apply]
    exact sum_le_sum_of_subset_of_nonneg (f := fun j => g ((σ ^ j) p))
      (range_mono hk) (fun _ _ _ => sq_nonneg _)
  have hc := sum_le_sum he
  rw [← mul_sum, sum_comm] at hc
  have hj (j : ℕ) : ∑ p ∈ G, g ((σ ^ j) p) ≤ ∑ p, g p := by
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ G)
      (fun p _ _ => show 0 ≤ g ((σ ^ j) p) from sq_nonneg _)).trans_eq
        (Equiv.sum_comp (σ ^ j) g)
  refine hc.trans ((mul_le_mul_of_nonneg_left (sum_le_sum (s := range d) fun j _ => hj j)
    (Nat.cast_nonneg _)).trans_eq ?_)
  rw [sum_const,card_range,nsmul_eq_mul,← mul_assoc,← pow_two]

/-- Selection by a nearby exit in a plane direction. The ambient energy,
mask and neighborhood need not have bounded diameter. -/
theorem exit_dissipation (hμ : ∀ a, μ a = a.1.1 ∨ μ a = a.1.2)
    (hp : Neighborhood P H) (hu : Regular U P) {G : Finset (Plaquette 4 n)}
    (hG : G ⊆ H) {d : ℕ} (hd : 0 < d)
    (hex : ∀ p ∈ G, ∃ k ≤ d, (along μ ^ k) p ∉ H) :
    energy V H + moment U P 3 + moment V G 2 / (4096 * (d : ℝ)^2) ≤
      energy U P + 1049108 * patchNoise U V H := by
  have hm : moment V G 2 ≤ (d : ℝ)^2 * variation V H μ := by
    have hs : moment V G 2 = ∑ p ∈ G, ‖output V H p‖^2 :=
      sum_congr rfl fun p h => by simp [output,mask,hG h]
    rw [hs]
    apply permutation_exit (along μ) (fun p => ‖output V H p‖)
    intro p h
    obtain ⟨k,hk,hw⟩ := hex p h
    exact ⟨k,hk,by simp [output,mask,hw]⟩
  refine le_trans (add_le_add (le_refl _) ?_) (dissipation U V P H μ hμ hp hu)
  rw [div_le_iff₀ (by positivity)]
  exact hm.trans_eq (by ring)

/-- The factor on the output is strictly larger than one, uniformly in
the volume, when every selected ray leaves the region within d steps. -/
theorem thin_descent (hμ : ∀ a, μ a = a.1.1 ∨ μ a = a.1.2)
    (hp : Neighborhood P H) (hu : Regular U P) {d : ℕ} (hd : 0 < d)
    (hex : ∀ p ∈ H, ∃ k ≤ d, (along μ ^ k) p ∉ H) :
    (1 + 1 / (4096 * (d : ℝ)^2)) * energy V H + moment U P 3 ≤
      energy U P + 1049108 * patchNoise U V H := by
  refine le_trans ?_ (exit_dissipation U V P H μ hμ hp hu (Subset.rfl) hd hex)
  have he := div_le_div_of_nonneg_right (energy_sandwich V H).2
    (by positivity : 0 ≤ 4096 * (d : ℝ)^2)
  rw [add_mul,one_mul,div_mul_eq_mul_div,one_mul]
  linarith only [he]

end Mettapedia.QuantumTheory.YangMills.SU2WilsonDyadicReserve
