import Mettapedia.QuantumTheory.YangMills.FreeMaxwellNonClustering
import Mettapedia.QuantumTheory.YangMills.WilsonBulkResponse

/-!
# Response of a regenerated plaquette

The tangent transfer has two different summability questions. A tenth
power is small in an unweighted row. Even that power cannot pay a
positive exponential rate on the displacement of the input label.
Here the Fourier multiplier includes the translated tiles, the aliases
and the first link noise. The passage from the compact Wilson integrals
to these coefficients is an analytic estimate.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical ENNReal Topology
open Filter MeasureTheory UnitAddTorus

namespace Mettapedia.QuantumTheory.YangMills.WilsonRegeneratedResponse

open FreeMaxwellNonClustering

section Alias
attribute [local instance high] instMeasureSpaceUnitAddCircle
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

abbrev Zone := UnitAddTorus (Fin 4)

/-- Transform of one face lifted to the sixteen translated double squares. -/
def tile (x : Zone) : ℂ :=
  ((∏ i : Fin 4, (1 + fourier 1 (x i))) *
    (1 + fourier 1 (x 0)) * (1 + fourier 1 (x 1))) / 16

@[fun_prop] theorem continuous_tile : Continuous tile := by
  unfold tile
  fun_prop

@[simp] theorem tile_zero : tile 0 = 4 := by
  norm_num [tile]

/-- Pull the output momentum back along doubling, so no choice of a
discontinuous half-angle appears in the multiplier. -/
def multiplier (x : Zone) : ℂ := tile (x+x) * (‖tile x‖^2 : ℝ) / 16

@[fun_prop] theorem continuous_multiplier : Continuous multiplier := by
  unfold multiplier
  fun_prop

@[simp] theorem multiplier_zero : multiplier 0 = 4 := by
  norm_num [multiplier]

def noise (x : Zone) : ℂ := tile (x+x) *
  ((momentumSq (n:=1) 0 (x+x) + momentumSq (n:=1) 1 (x+x) : ℝ) : ℂ) / 4

@[fun_prop] theorem continuous_noise : Continuous noise := by
  unfold noise
  have hc (i : Fin 4) := continuous_momentumSq (n:=1) i
  fun_prop

def branch (a x : Zone) : ℂ :=
  multiplier (x+a) * (symbol (n:=1) (x+a) : ℂ)

theorem branch_memLp (a : Zone) : MemLp (branch a) 2 volume := by
  have h : Continuous (fun x : Zone => multiplier (x+a)) := by fun_prop
  have hm : Measurable (symbol (n:=1)) :=
    (((continuous_momentumSq 0).add (continuous_momentumSq 1)).measurable).div
      continuous_momentumSqTotal.measurable
  refine (h.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).mono
    (h.measurable.mul (Complex.measurable_ofReal.comp
      (hm.comp (continuous_id.add continuous_const).measurable))).aestronglyMeasurable ?_
  refine ae_of_all _ fun x => ?_
  have hx := symbol_mem_Icc (n:=1) (x+a)
  dsimp [branch]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx.1]
  exact mul_le_of_le_one_right (norm_nonneg _) hx.2

def aliases : Finset Zone :=
  (Finset.univ : Finset (Fin 4 → Bool)).image
    (fun b i => if b i then ((1/2:ℝ) : UnitAddCircle) else 0)

theorem zero_mem_aliases : (0 : Zone) ∈ aliases :=
  Finset.mem_image.mpr ⟨fun _ => false,Finset.mem_univ _,rfl⟩

/-- The diagonal 01,01 entry of the cross covariance on the doubled
momentum torus. The coefficient array is the spatial column with zeros
inserted off the even sublattice. -/
def cross (x : Zone) : ℂ := noise x + ∑ a ∈ aliases, branch a x

theorem cross_memLp : MemLp cross 2 volume :=
  (continuous_noise.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).add
    (memLp_finsetSum aliases (fun a _ => branch_memLp a))

private def regular (x : Zone) := noise x + ∑ a ∈ aliases.erase 0, branch a x

private def patch : Set Zone :=
  ⋂ a ∈ aliases.erase 0, (fun x : Zone => x+a) ⁻¹' momentumOffOrigin (n:=1)

private theorem open_patch : IsOpen patch :=
  isOpen_biInter_finset fun _ _ => isOpen_momentumOffOrigin.preimage
    (continuous_id.add continuous_const)

private theorem patch_zero : (0 : Zone) ∈ patch := by
  apply Set.mem_iInter₂.mpr
  intro a ha
  have hn := (Finset.mem_erase.mp ha).1
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  have hh : 0 < momentumSqTotal (n:=1) a :=
    (momentumSq_pos (n:=1) (μ:=i) (x:=a) hi).trans_le
      (Finset.single_le_sum (f:=fun i => momentumSq (n:=1) i a)
        (fun i _ => momentumSq_nonneg i a) (Finset.mem_univ _))
  simpa only [Set.mem_preimage,zero_add,momentumOffOrigin,Set.mem_ofPred_eq] using hh.ne'

private theorem regular_continuous : ContinuousOn regular patch := by
  refine continuous_noise.continuousOn.add (continuousOn_finsetSum _ fun a ha => ?_)
  exact ((continuous_multiplier.comp (continuous_id.add continuous_const)).continuousOn).mul
    (continuousOn_symbol.comp (continuous_id.add continuous_const).continuousOn
      fun _ hx => Set.mem_iInter₂.mp hx a ha)

private theorem split_cross (x : Zone) :
    cross x = regular x + multiplier x * (symbol (n:=1) x : ℂ) := by
  rw [cross,← Finset.sum_erase_add _ _ zero_mem_aliases,← add_assoc]
  simp only [regular,branch,add_zero]

/-- The nonzero aliases have a common limit on the two axes. The
zero alias contributes four on axis zero and zero on axis two. -/
theorem cross_not_summable : ¬ Summable fun k => ‖mFourierCoeff cross k‖ := by
  have h₀ : patch ∈ 𝓝 (0 : Zone) := open_patch.mem_nhds patch_zero
  have h₁ : 𝓝[patch ∩ axisZero (n:=1)] (0 : Zone) = 𝓝[axisZero (n:=1)] 0 :=
    nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds h₀)
  have h₂ : 𝓝[patch ∩ axisTwo (n:=1)] (0 : Zone) = 𝓝[axisTwo (n:=1)] 0 :=
    nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds h₀)
  let : (𝓝[patch ∩ axisZero (n:=1)] (0 : Zone)).NeBot := h₁.symm ▸ neBot_axisZero
  let : (𝓝[patch ∩ axisTwo (n:=1)] (0 : Zone)).NeBot := h₂.symm ▸ neBot_axisTwo
  have hc : ContinuousOn cross (patch ∩ momentumOffOrigin (n:=1)) := by
    conv => arg 1; ext x; rw [split_cross]
    exact (regular_continuous.mono Set.inter_subset_left).add
      (continuous_multiplier.continuousOn.mul (continuousOn_symbol.mono Set.inter_subset_right))
  have hr := regular_continuous.continuousAt h₀
  refine not_summable_norm_mFourierCoeff cross_memLp
    (open_patch.inter isOpen_momentumOffOrigin) hc (x₀:=0)
    (S₁:=patch ∩ axisZero) (S₂:=patch ∩ axisTwo)
    (fun _ hx => ⟨hx.1,(symbol_axisZero hx.2).1⟩)
    (fun _ hx => ⟨hx.1,(symbol_axisTwo hx.2).1⟩)
    (a₁:=regular 0 + multiplier 0) (a₂:=regular 0) ?_ ?_ ?_
  · rw [h₁]
    refine (hr.tendsto.add (continuous_multiplier.tendsto 0)).mono_left
      nhdsWithin_le_nhds |>.congr' (eventually_nhdsWithin_of_forall fun x hx => ?_)
    simp [split_cross,(symbol_axisZero hx).2]
  · rw [h₂]
    refine (hr.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (eventually_nhdsWithin_of_forall fun x hx => ?_)
    simp [split_cross,(symbol_axisTwo hx).2]
  · simp

/-- The tenth power from the first term surviving four radial Taylor
subtractions still cannot have an exponential majorant. -/
theorem tenth_no_exponential (K η : ℝ) (hη : 0 < η) :
    ¬ ∀ k : Fin 4 → ℤ, ‖mFourierCoeff cross k‖ ^ 10 ≤
      K * Real.exp (-η * ∑ i, |(k i : ℝ)|) := by
  intro h
  apply cross_not_summable
  have hh : 0 < η/10 := by positivity
  have hs : Summable fun k : Fin 4 → ℤ =>
      Real.exp (-(η/10) * ∑ i, |(k i : ℝ)|) := by
    refine (summable_prod_pi (a := fun z : ℤ => Real.exp (-(η/10)*|(z : ℝ)|))
      (fun z => (Real.exp_pos _).le) (summable_exp_neg_abs hh) 4).congr fun k => ?_
    rw [Finset.mul_sum, Real.exp_sum]
  apply Summable.of_nonneg_of_le (fun k => norm_nonneg _) _ (hs.mul_left (|K|+1))
  intro k
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (show (10:ℕ) ≠ 0 by decide)).mp
  rw [mul_pow,← Real.exp_nat_mul]
  have hK : K ≤ (|K|+1)^10 := by
    refine (le_abs_self K).trans ((le_add_of_nonneg_right zero_le_one).trans ?_)
    exact le_self_pow₀ (by simp) (by decide)
  refine (h k).trans ?_
  convert mul_le_mul_of_nonneg_right hK
    (Real.exp_pos (-η * ∑ i, |(k i : ℝ)|)).le using 2
  push_cast
  ring_nf

/-- Uniformity in the volume forces the same bound on every fixed
displacement in the limit. The envelope need only hold eventually
at each displacement. -/
theorem no_uniform_mixed_row {ι : Type*} {l : Filter ι} [l.NeBot]
    {row : ι → (Fin 4 → ℤ) → ℝ} {a η : ℝ} (ha : 0 < a) (hη : 0 < η)
    (hl : ∀ k, Tendsto (fun i => row i k) l (𝓝 (a * ‖mFourierCoeff cross k‖^10))) :
    ¬ ∃ K : ℝ, ∀ k, ∀ᶠ i in l,
      row i k ≤ K * Real.exp (-η * ∑ j, |(k j : ℝ)|) := by
  rintro ⟨K,h⟩
  apply tenth_no_exponential (K/a) η hη
  intro k
  rw [div_mul_eq_mul_div, le_div_iff₀ ha, mul_comm _ a]
  exact le_of_tendsto (hl k) (h k)

private def shift (j : Fin 4) : Zone := Pi.single j ((1/2:ℝ) : UnitAddCircle)

private lemma double_half :
    ((1/2:ℝ) : UnitAddCircle) + ((1/2:ℝ) : UnitAddCircle) = 0 := by
  rw [← AddCircle.coe_add,show (1/2:ℝ)+1/2 = 1 by norm_num,AddCircle.coe_period]

private lemma shift_twice (j : Fin 4) : shift j + shift j = 0 := by
  ext i
  by_cases h : i = j
  · subst i; simpa [shift] using double_half
  simp [shift,Pi.single_eq_of_ne h]

private lemma shift_alias (j : Fin 4) (a : Zone) (ha : a ∈ aliases) :
    shift j + a ∈ aliases := by
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp ha
  refine Finset.mem_image.mpr ⟨fun i => if i = j then !(b i) else b i,Finset.mem_univ _,?_⟩
  ext i
  by_cases h : i = j
  · subst i; cases hj : b j <;> simp [shift,hj]
    simpa using double_half.symm
  simp [shift,h]

theorem cross_periodic (j : Fin 4) (x : Zone) : cross (x + shift j) = cross x := by
  have hn : noise (x + shift j) = noise x := by
    unfold noise
    rw [add_add_add_comm,shift_twice,add_zero]
  rw [cross,cross,hn]
  refine congrArg (fun z : ℂ => noise x + z) ?_
  apply Finset.sum_nbij' (shift j + ·) (shift j + ·) (shift_alias j) (shift_alias j)
  · intro a _; simp [← add_assoc,shift_twice]
  · intro a _; simp [← add_assoc,shift_twice]
  · intro a _; simp [branch,add_assoc]

private lemma character_odd (k : ℤ) (hk : Odd k) :
    fourier k ((1/2:ℝ) : UnitAddCircle) = -1 := by
  obtain ⟨q,rfl⟩ := hk
  have hh : fourier 1 ((1/2:ℝ) : UnitAddCircle) = -1 := by
    simpa using fourier_add_half_inv_index (n:=1) one_ne_zero (show (0:ℝ)<1 by norm_num)
      (0 : UnitAddCircle)
  rw [fourier_add,hh,mul_comm (2:ℤ),fourier_apply,mul_smul,two_smul,double_half,
    smul_zero,AddCircle.toCircle_zero]
  simp

/-- Only the even sites of the Fourier lift encode physical displacements. -/
theorem odd_coefficient (k : Fin 4 → ℤ) (j : Fin 4) (hj : Odd (k j)) :
    mFourierCoeff cross k = 0 := by
  have hc : mFourier (-k) (shift j) = -1 := by
    simp only [mFourier,ContinuousMap.coe_mk]
    rw [Finset.prod_eq_single j]
    · simpa only [shift,Pi.single_eq_same,Pi.neg_apply] using character_odd _ hj.neg
    · intro i _ hi
      simp [shift,Pi.single_eq_of_ne hi]
    · simp
  have he (x : Zone) : mFourier (-k) (x+shift j) = -mFourier (-k) x := by
    suffices h : mFourier (-k) (x+shift j) = mFourier (-k) x * mFourier (-k) (shift j) by
      simpa only [hc,mul_neg_one] using h
    simp only [mFourier,ContinuousMap.coe_mk,Pi.add_apply,fourier_apply,
      smul_add,AddCircle.toCircle_add,Circle.coe_mul,Finset.prod_mul_distrib]
  have hi := integral_add_right_eq_self (μ:=volume) (fun x => mFourier (-k) x • cross x)
    (shift j)
  simp only [cross_periodic,he,neg_smul,integral_neg] at hi
  exact neg_eq_self.mp hi

/-- The exponentially weighted bound fails on actual integer
displacements, without postulating limits for unphysical labels. -/
theorem no_double_row {ι : Type*} {l : Filter ι} [l.NeBot]
    {row : ι → (Fin 4 → ℤ) → ℝ} {a η : ℝ} (ha : 0 < a) (hη : 0 < η)
    (hl : ∀ k, Tendsto (fun i => row i k) l
      (𝓝 (a * ‖mFourierCoeff cross (k+k)‖^10))) :
    ¬ ∃ K : ℝ, ∀ k, ∀ᶠ i in l,
      row i k ≤ K * Real.exp (-η * ∑ j, |(k j : ℝ)|) := by
  rintro ⟨K,h⟩
  apply tenth_no_exponential (|K|/a) (η/2) (by positivity)
  intro k
  by_cases he : ∀ j, Even (k j)
  · choose m hm using he
    have hk : k = m + m := funext hm
    rw [hk,div_mul_eq_mul_div,le_div_iff₀ ha,mul_comm _ a]
    have hc : (∑ j, |((m+m) j : ℝ)|) = 2*∑ j, |(m j:ℝ)| := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp [← two_mul,abs_mul]
    rw [hc,show -(η/2)*(2*∑ j, |(m j:ℝ)|) = -η*∑ j, |(m j:ℝ)| by ring]
    exact (le_of_tendsto (hl m) (h m)).trans
      (mul_le_mul_of_nonneg_right (le_abs_self K) (Real.exp_pos _).le)
  · push Not at he
    obtain ⟨j,hj⟩ := he
    rw [odd_coefficient k j hj,norm_zero,zero_pow (by decide : 10 ≠ 0)]
    positivity

theorem tenth_summable : Summable fun k => ‖mFourierCoeff cross k‖ ^ 10 := by
  let f := cross_memLp.toLp cross
  have hc (k) : mFourierCoeff f k = mFourierCoeff cross k := by
    apply integral_congr_ae
    filter_upwards [cross_memLp.coeFn_toLp] with x hx
    dsimp only [f]
    rw [hx]
  have hs := (hasSum_sq_mFourierCoeff f).summable
  simp_rw [hc] at hs
  have ht := hs.tendsto_cofinite_zero
  refine Summable.of_norm_bounded_eventually hs ?_
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with k hk
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),show (10:ℕ) = 2*5 by decide,pow_mul]
  exact pow_le_of_le_one (sq_nonneg _) (le_of_lt hk) (by decide)

end Alias

open WilsonBulkResponse

/-- The input intervals are the angular bounds for the two-level
stationary problem. Entry four refers to degree five in the energy. -/
theorem second_sign {a b c d e : ℝ}
    (ha : a ∈ Set.Icc (10000/13597 : ℝ) (10000/13595))
    (hb : b ∈ Set.Icc (-978/10^6 : ℝ) (-802/10^6))
    (hc : c ∈ Set.Icc (-1952/10^8 : ℝ) (331/10^8))
    (hd : |d| ≤ 312/10^8) (he : |e| ≤ 88/10^8) :
    let j := jet a b c d e
    73545/10^5 ≤ j 0 ∧ 11866/10^5 ≤ j 1 ∧ 3122/10^5 ≤ j 2 ∧
    992/10^5 ≤ j 3 ∧ j 4 ∈ Set.Ioo (347/10^5 : ℝ) (3665/10^6) := by
  simp [jet] at *
  rw [abs_le] at hd he
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

variable {ι : Type*}

/-- Sum over arbitrarily many input faces. The square budget, rather
than the cardinality of the support, controls the tenth powers. -/
theorem tenth_row (A : Finset ι) (b : ι → ℝ)
    (hmax : ∀ i ∈ A, |b i| ≤ 161/1000) (hs : ∑ i ∈ A, (b i)^2 ≤ 1) :
    ∑ i ∈ A, (b i)^10 < 1/2000000 := by
  calc
    _ ≤ ∑ i ∈ A, (161/1000:ℝ)^8*(b i)^2 := by
      apply Finset.sum_le_sum
      intro i hi
      have hh := pow_le_pow_left₀ (abs_nonneg _) (hmax i hi) 8
      rw [Even.pow_abs (by decide : Even 8)] at hh
      rw [show (b i)^10 = (b i)^8*(b i)^2 by ring]
      exact mul_le_mul_of_nonneg_right hh (sq_nonneg _)
    _ ≤ (161/1000:ℝ)^8*1 := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hs (by norm_num)
    _ < _ := by norm_num

def debit (A : Finset ι) (c b : ι → ℝ) := ∑ i ∈ A, c i * b i ^ 10

theorem debit_bound (A : Finset ι) (c b : ι → ℝ)
    (hc : ∀ i ∈ A, c i ∈ Set.Icc (0:ℝ) (396/10^5))
    (hmax : ∀ i ∈ A, |b i| ≤ 161/1000) (hs : ∑ i ∈ A, (b i)^2 ≤ 1) :
    debit A c b ∈ Set.Ico (0:ℝ) ((396/10^5)/2000000) := by
  have hp (i : ι) : 0 ≤ b i ^ 10 := Even.pow_nonneg (by decide : Even 10) _
  constructor
  · exact Finset.sum_nonneg fun i hi => mul_nonneg (hc i hi).1 (hp i)
  calc
    _ ≤ ∑ i ∈ A, (396/10^5:ℝ)*b i^10 :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hc i hi).2 (hp i)
    _ < _ := by
      rw [← Finset.mul_sum]
      linarith only [tenth_row A b hmax hs]

/-- Comparison of successive fifth coefficients. The same constants
work for all choices of the original set and its interpolation. -/
theorem regenerated_interval (A : Finset ι) (c b : ι → ℝ)
    {z c₁ c₂ : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1)
    (h₁ : c₁ ∈ Set.Icc (382/10^5 : ℝ) (396/10^5))
    (h₂ : c₂ ∈ Set.Icc (347/10^5 : ℝ) (3665/10^6))
    (hc : ∀ i ∈ A, c i ∈ Set.Icc (0:ℝ) (396/10^5))
    (hmax : ∀ i ∈ A, |b i| ≤ 161/1000) (hs : ∑ i ∈ A, (b i)^2 ≤ 1) :
    c₂ - z * debit A c b ∈ Set.Ioo (7/8*c₁) (24/25*c₁) := by
  have h := debit_bound A c b hc hmax hs
  have lo := mul_nonneg hz.1 h.1
  have hi := mul_le_of_le_one_left h.1 hz.2
  exact ⟨by linarith [h.2,h₁.2,h₂.1],by linarith [h₁.1,h₂.2]⟩

open WilsonConnectedResponse
open Finset

/-- Probe survives removal of the constant and quadratic terms. -/
theorem quartic_positive {v a : ℝ} (hv : 4/5 ≤ v) (ha : 119/1000 ≤ a) :
    1/2 < a^4 * heatFourth v 0 := by
  have he : heatFourth v 0 = 15/2 * (693*v^3) := by norm_num [heatFourth]
  rw [he]
  have hv0 : 0 ≤ v := by linarith
  calc
    _ < (119/1000:ℝ)^4 * (15/2 * (693*(4/5)^3)) := by norm_num
    _ ≤ _ := by gcongr

theorem terminal_heat {v r : ℝ} (hv : v ∈ Set.Icc (0:ℝ) (136/100))
    (hr : |r| ≤ 41/100) : |heatFourth v r| ≤ 16650 := by
  obtain ⟨hl,hu⟩ := hv
  have h : heatFourth v r = heatFourth v |r| := by
    simp only [heatFourth, Even.pow_abs (by decide : Even 2),
      Even.pow_abs (by decide : Even 4), Even.pow_abs (by decide : Even 6)]
  rw [h,abs_of_nonneg (by unfold heatFourth; positivity)]
  calc
    _ ≤ heatFourth (136/100) (41/100) := by unfold heatFourth; gcongr
    _ ≤ _ := by norm_num [heatFourth]

/-- Fourth-power summation avoids paying the full number of sites. -/
theorem terminal_row (P : Finset ι) (w a v r : ι → ℝ)
    (hw : ∀ i ∈ P, 0 ≤ w i)
    (hv : ∀ i ∈ P, v i ∈ Set.Icc (0:ℝ) (136/100))
    (hr : ∀ i ∈ P, |r i| ≤ 41/100)
    (ha : ∑ i ∈ P, w i * a i ^ 4 ≤ (41/100:ℝ)^4) :
    ∑ i ∈ P, 32 * w i * a i ^ 4 * |heatFourth (v i) (r i)| ≤ 15056 := by
  calc
    _ ≤ ∑ i ∈ P, (32 * 16650) * (w i * a i ^ 4) := by
      refine sum_le_sum fun i hi => ?_
      have hn := hw i hi
      refine (mul_le_mul_of_nonneg_left (terminal_heat (hv i hi) (hr i hi))
        (by positivity : 0 ≤ 32 * w i * a i ^ 4)).trans_eq ?_
      ring
    _ ≤ _ := by rw [← mul_sum]; linarith

/-- Four applications of Cauchy--Schwarz give a small positive
spatial moment from the derivative of the transfer symbol. -/
theorem weighted_square (A : Finset ι) (w b : ι → ℝ)
    (hs : ∑ i ∈ A, (b i)^2 ≤ 1)
    (hd : ∑ i ∈ A, (w i)^16 * (b i)^2 ≤ 625) :
    ∑ i ∈ A, w i * (b i)^2 < 3/2 := by
  let s (n : ℕ) := ∑ i ∈ A, (w i)^n * (b i)^2
  have step (n : ℕ) : s n ^ 2 ≤ s (2*n) := by
    have hc := sum_mul_sq_le_sq_mul_sq A (fun i => (w i)^n * b i) b
    simp only [mul_assoc, ← sq, mul_pow, ← pow_mul, Nat.mul_comm n 2] at hc
    exact hc.trans (mul_le_of_le_one_right
      (sum_nonneg (fun _ _ => mul_nonneg (by rw [pow_mul]; positivity) (sq_nonneg _))) hs)
  have reduce (n : ℕ) {c : ℝ} (hc : 0 ≤ c) (h : s (2*n) < c^2) : s n < c := by
    by_contra! h'
    exact h.not_ge ((pow_le_pow_left₀ hc h' 2).trans (step n))
  have h8 : s 8 < ((3/2:ℝ)^2^3) :=
    reduce 8 (by positivity) (hd.trans_lt (by norm_num))
  have h4 : s 4 < ((3/2:ℝ)^2^2) := reduce 4 (by positivity)
    (by norm_num at h8 ⊢; exact h8)
  have h2 : s 2 < (3/2:ℝ)^2 := reduce 2 (by positivity) (by norm_num at h4 ⊢; exact h4)
  simpa only [s,pow_one] using reduce 1 (by norm_num : (0:ℝ) ≤ 3/2) h2

theorem weighted_debit (A : Finset ι) (c w b : ι → ℝ)
    (hc : ∀ i ∈ A, c i ∈ Set.Icc (0:ℝ) (396/10^5)) (hw : ∀ i ∈ A, 0 ≤ w i)
    (hmax : ∀ i ∈ A, |b i| ≤ 161/1000) (hs : ∑ i ∈ A, (b i)^2 ≤ 1)
    (hd : ∑ i ∈ A, (w i)^16 * (b i)^2 ≤ 625) :
    ∑ i ∈ A, w i * (c i * (b i)^10) <
      (396/10^5:ℝ) * (161/1000)^8 * (3/2) := by
  have h := weighted_square A w b hs hd
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left h (by norm_num :
    (0:ℝ) < 396/10^5 * (161/1000)^8))
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [show w i * (c i * (b i)^10) = c i * |b i|^8 * (w i * (b i)^2) by
        rw [Even.pow_abs (by decide : Even 8)]; ring]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (hc i hi).2 (pow_le_pow_left₀ (abs_nonneg _) (hmax i hi) 8)
      (by positivity) (by norm_num)) (mul_nonneg (hw i hi) (sq_nonneg _))

/-- Leading mixed row with earlier labels summed with a positive
spatial moment. The constants leave strict room for the analytic errors. -/
theorem mixed_row {κ : Type*} (P : Finset ι) (Q : Finset κ)
    (e : ι → ℝ) (c : κ → ℝ) (w b : ι → κ → ℝ)
    (he : ∀ i ∈ P, 0 ≤ e i) (ht : ∑ i ∈ P, e i ≤ 15056)
    (hc : ∀ j ∈ Q, c j ∈ Set.Icc (0:ℝ) (396/10^5))
    (hw : ∀ i ∈ P, ∀ j ∈ Q, 0 ≤ w i j)
    (hd : ∀ i ∈ P, ∑ j ∈ Q, (w i j)^16 * (b i j)^2 ≤ 625)
    (hmax : ∀ i ∈ P, ∀ j ∈ Q, |b i j| ≤ 161/1000)
    (hs : ∀ i ∈ P, ∑ j ∈ Q, (b i j)^2 ≤ 1) :
    ∑ i ∈ P, ∑ j ∈ Q, e i * (w i j * (c j * (b i j)^10)) <
      1105920 * (382/10^5 : ℝ) / 10^8 := by
  calc
    _ ≤ ∑ i ∈ P, e i * (396/10^5 * (161/1000)^8 * (3/2)) := by
      refine sum_le_sum fun i hi => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        (weighted_debit Q c (w i) (b i) hc (hw i hi) (hmax i hi) (hs i hi) (hd i hi)).le (he i hi)
    _ < _ := by rw [← sum_mul]; linarith only [ht]

/-- A nonzero leading response rules out a quadratic estimate in the
input size with constants fixed before the volume. -/
theorem no_quadratic {ι : Type*} {l : Filter ι} [l.NeBot]
    {out inp : ι → ℝ} {a : ℝ} (ha : 0 < a) (hi : Tendsto inp l (𝓝 0))
    (hp : ∀ᶠ i in l, 0 < inp i)
    (ho : Tendsto (fun i => out i / inp i) l (𝓝 a)) :
    ¬ ∃ C : ℝ, ∀ᶠ i in l, out i ≤ C * (inp i)^2 := by
  rintro ⟨C,h⟩
  have hu : Tendsto (fun i => C*inp i) l (𝓝 0) := by simpa using hi.const_mul C
  apply ha.not_ge
  refine le_of_tendsto_of_tendsto ho hu ?_
  filter_upwards [hp,h] with i hpi hi
  exact (div_le_iff₀ hpi).mpr (by rw [mul_assoc,← pow_two]; exact hi)

end Mettapedia.QuantumTheory.YangMills.WilsonRegeneratedResponse
