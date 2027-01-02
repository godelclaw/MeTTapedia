import Mettapedia.QuantumTheory.YangMills.TransferSeam
import Mettapedia.QuantumTheory.YangMills.TransferReflection

/-!
# Transfer through typical sections

A lower bound for a transition kernel on pairs of good sections controls
the whole thermal trace through the probability of a good section. The
restriction is made under the ordinary periodic integral, so no estimate
on the mass of the good set in an individual excited state is needed.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter
open scoped InnerProductSpace

namespace Mettapedia.QuantumTheory.YangMills.CompactTransferGap.IntegralKernel

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] (μ : Measure X) [IsProbabilityMeasure μ]

private theorem matrix_bound (A : C(X × X, ℝ)) (h : ‖operator μ A‖ ≤ 1)
    {f : X → ℝ} (hf : MemLp f 2 μ) :
    (∫ p, A p * (f p.1 * f p.2) ∂μ.prod μ) ≤ ∫ x, f x ^ 2 ∂μ := by
  let v := hf.toLp f
  have he : v =ᵐ[μ] f := hf.coeFn_toLp
  have hl : (∫ p, A p * (f p.1 * f p.2) ∂μ.prod μ) = ⟪v, operator μ A v⟫_ℝ := by
    rw [inner_operator_prod]
    apply integral_congr_ae
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae he, Measure.quasiMeasurePreserving_snd.ae he]
      with p hx hy
    exact congrArg (A p * ·) (congrArg₂ (· * ·) hx.symm hy.symm)
  have hr : (∫ x, f x ^ 2 ∂μ) = ‖v‖^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [he] with x hx
    change f x ^ 2 = v x * v x
    rw [hx,sq]
  rw [hl,hr,sq]
  refine (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  simpa using ((operator μ A).le_of_opNorm_le h v)
/-- Compare two kernels against a rank-one lower bound for the transition.
The majorant for the second kernel will be the product of the square roots
of its diagonal entries. -/
theorem bridge_comparison (K J : C(X × X, ℝ))
    (hk : ‖operator μ K‖ ≤ 1) (hj : ‖operator μ J‖ ≤ 1)
    {u v : X → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ)
    {η : ℝ} (hη : 0 ≤ η) (hb : ∀ x y, η * (v x * v y) ≤ K (x,y))
    (hd : ∀ x y, J (x,y) ≤ u x * u y) :
    η * ((∫ x, v x * u x ∂μ)^2 - ∫ x, v x ^ 2 ∂μ) ≤
      (∫ x, u x ^ 2 ∂μ) - ∫ p, K p * J p ∂μ.prod μ := by
  have huv : Integrable (fun x => v x * u x) μ := hv.integrable_mul hu
  have hi {f : X → ℝ} (hf : MemLp f 2 μ) (A : C(X × X, ℝ)) :
      Integrable (fun p => A p * (f p.1 * f p.2)) (μ.prod μ) := by
    have hh := hf.integrable (by norm_num)
    exact (hh.mul_prod hh).bdd_mul A.continuous.aestronglyMeasurable
      (ae_of_all _ A.norm_coe_le_norm)
  have he := (huv.mul_prod huv).sub (hi hv J)
  refine (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (matrix_bound μ J hj hv) _) hη).trans ?_
  refine le_trans ?_ (sub_le_sub_right (matrix_bound μ K hk hu) _)
  rw [sq,← integral_prod_mul,← integral_sub (huv.mul_prod huv) (hi hv J),
    ← integral_const_mul,← integral_sub (hi hu K) (integrable_continuous_fun _ (by fun_prop))]
  apply integral_mono (he.const_mul η)
    ((hi hu K).sub (integrable_continuous_fun _ (by fun_prop)))
  rintro ⟨x,y⟩
  dsimp
  linarith only [mul_le_mul_of_nonneg_right (hb x y) (sub_nonneg.mpr (hd x y))]
omit [SecondCountableTopology X] in
private theorem contract_norm {K : C(X × X, ℝ)} (hk : ‖operator μ K‖ ≤ 1) (v : Hilbert μ) :
    ‖operator μ K v‖ ≤ ‖v‖ := by simpa using (operator μ K).le_of_opNorm_le hk v

theorem power_contracts {K : C(X × X, ℝ)} (hs : ∀ x y, K (x,y) = K (y,x))
    (hk : ‖operator μ K‖ ≤ 1) (n : ℕ) :
    ‖operator μ (kernelPower μ K n)‖ ≤ 1 := by
  induction n with
  | zero => exact hk
  | succ n ih =>
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
    have he : toContinuous μ (kernelPower μ K (n+1)) f =
        toContinuous μ (kernelPower μ K n) (operator μ K f) := by
      ext x
      change ⟪sectionMap μ (kernelPower μ K (n+1)) x, f⟫_ℝ =
        ⟪sectionMap μ (kernelPower μ K n) x, operator μ K f⟫_ℝ
      rw [section_succ μ K hs]
      exact symmetric_operator μ K hs _ _
    change ‖BoundedContinuousFunction.toLp 2 μ ℝ (toContinuous μ (kernelPower μ K (n+1)) f)‖ ≤ _
    rw [he,one_mul]
    exact (contract_norm μ ih _).trans (contract_norm μ hk _)

private theorem gram_entry {K : C(X × X, ℝ)} (hs : ∀ x y, K (x,y) = K (y,x))
    (n : ℕ) (x y : X) :
    kernelPower μ K (2*n+1) (x,y) =
      ⟪sectionMap μ (kernelPower μ K n) x, sectionMap μ (kernelPower μ K n) y⟫_ℝ := by
  rw [show 2*n+1 = n+1+n by omega, ← convolution_power]
  let P := kernelPower μ K n
  change (∫ z, P (x,z) * P (z,y) ∂μ) =
    ⟪ContinuousMap.toLp 2 μ ℝ (P.curry x), ContinuousMap.toLp 2 μ ℝ (P.curry y)⟫_ℝ
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ (P.curry x),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ (P.curry y)] with z hx hy
  change P (x,z) * P (z,y) = (ContinuousMap.toLp 2 μ ℝ (P.curry y)) z *
    (ContinuousMap.toLp 2 μ ℝ (P.curry x)) z
  rw [hx,hy,mul_comm]
  exact congrArg (· * P (x,z)) (kernelPower_symmetric μ K hs n z y)

/-- Thermal mass of a measurable set of sections in a cycle of length
`2*(n+1)`, before division by the trace. -/
def sectionMass (K : C(X × X, ℝ)) (n : ℕ) (G : Set X) : ℝ :=
  ∫ x in G, kernelPower μ K (2*n+1) (x,x) ∂μ

/-- A lower bound on the two-step kernel on good pairs forces a loss in
successive even traces when more than one unit of thermal mass lies there.
The base transfer is normalized to have operator norm at most one. -/
theorem bridge_trace {K : C(X × X, ℝ)} (hs : ∀ x y, K (x,y) = K (y,x))
    (hk : ‖operator μ K‖ ≤ 1) (hp : ∀ z, 0 ≤ K z)
    {G : Set X} (hg : MeasurableSet G) {η : ℝ} (hη : 0 ≤ η)
    (hb : ∀ x ∈ G, ∀ y ∈ G, η * (‖sectionMap μ K x‖ * ‖sectionMap μ K y‖) ≤
      kernelPower μ K 1 (x,y)) (n : ℕ) :
    η * (sectionMass μ K n G ^ 2 - sectionMass μ K n G) ≤
      diagonal μ (kernelPower μ K (2*n+1)) - diagonal μ (kernelPower μ K (2*(n+1)+1)) := by
  let u : C(X, ℝ) := ⟨fun x => ‖sectionMap μ (kernelPower μ K n) x‖, by fun_prop⟩
  let v := G.indicator u
  have hu : MemLp u 2 μ := ContinuousMap.memLp μ ℝ u
  have hv : MemLp v 2 μ := hu.indicator hg.nullMeasurableSet
  have hxy (x y : X) : kernelPower μ K (2*n+1) (x,y) ≤ u x * u y := by
    rw [gram_entry μ hs]
    exact real_inner_le_norm _ _
  have hx (x : X) : kernelPower μ K (2*n+1) (x,x) = u x ^ 2 := by
    rw [gram_entry μ hs,real_inner_self_eq_norm_sq]
    rfl
  have small (x : X) (j : ℕ) : ‖sectionMap μ (kernelPower μ K j) x‖ ≤ ‖sectionMap μ K x‖ := by
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      rw [section_succ μ K hs]
      exact (contract_norm μ hk _).trans ih
  have hlo (x y : X) : η * (v x * v y) ≤ kernelPower μ K 1 (x,y) := by
    by_cases h : x ∈ G ∧ y ∈ G
    · simp only [v, Set.indicator_of_mem h.1, Set.indicator_of_mem h.2]
      exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul (small x n) (small y n)
        (norm_nonneg (sectionMap μ (kernelPower μ K n) y)) (norm_nonneg _)) hη) (hb x h.1 y h.2)
    · have h0 : v x * v y = 0 := by
        rcases not_and_or.mp h with h | h <;> simp [v,h]
      rw [h0,mul_zero]
      exact kernelPower_nonneg μ hp _ _
  have h1 : (∫ x, v x * u x ∂μ) = sectionMass μ K n G := by
    rw [sectionMass,← integral_indicator hg]
    apply integral_congr_ae
    filter_upwards with x
    by_cases h : x ∈ G <;> simp [v,h,hx,sq]
  have h2 : (∫ x, v x ^ 2 ∂μ) = sectionMass μ K n G := by
    rw [sectionMass,← integral_indicator hg]
    apply integral_congr_ae
    filter_upwards with x
    by_cases h : x ∈ G <;> simp [v,h,hx]
  have h3 : (∫ p, kernelPower μ K 1 p * kernelPower μ K (2*n+1) p ∂μ.prod μ) =
      diagonal μ (kernelPower μ K (2*(n+1)+1)) := by
    rw [show 2*(n+1)+1 = 1+1+(2*n+1) by omega,← convolution_power,
      integral_prod _ (integrable_continuous_fun _ (by fun_prop))]
    apply integral_congr_ae
    filter_upwards with x
    change _ = ∫ y, kernelPower μ K 1 (x,y) * kernelPower μ K (2*n+1) (y,x) ∂μ
    apply integral_congr_ae
    filter_upwards with y
    rw [kernelPower_symmetric μ K hs (2*n+1) x y]
  have h := bridge_comparison μ _ _ (power_contracts μ hs hk 1)
    (power_contracts μ hs hk (2*n+1)) hu hv hη hlo hxy
  rw [h1,h2,h3] at h
  simpa only [diagonal,hx] using h

private theorem reach {r η a s t m : ℝ} (hr : 0 ≤ r) (he : 0 ≤ η) (he' : η*r ≤ 1)
    (ha : 0 ≤ a) (ha' : a ≤ r) (hi : a*s ≤ 1)
    (hs : 0 ≤ s) (ht : t ≤ s) (hm : r*s ≤ m)
    (hl : η*(m^2-m) ≤ s-t) :
    ((1-η*r)*a + η*r*r)*t ≤ 1 := by
  let b := (1-η*r)*a + η*r*r
  have hb : 0 ≤ b := add_nonneg (mul_nonneg (sub_nonneg.mpr he') ha) (by positivity)
  have hbr : b ≤ r := by
    unfold b
    linarith only [mul_le_mul_of_nonneg_left ha' (sub_nonneg.mpr he')]
  rcases le_or_gt (b*s) 1 with h|h
  · exact (mul_le_mul_of_nonneg_left ht hb).trans h
  have hu := h.le.trans (mul_le_mul_of_nonneg_right hbr hs)
  have hq : r*s*(r*s-1) ≤ m^2-m := by
    rw [sq, ← mul_sub_one m m]
    exact mul_le_mul hm (sub_le_sub_right hm _) (sub_nonneg.mpr hu) (zero_le_one.trans (hu.trans hm))
  have hcost : η*r*(r*s-1) ≤ b*(s-t) := by
    calc η*r*(r*s-1)
        _ ≤ b*s*(η*r*(r*s-1)) := le_mul_of_one_le_left
          (mul_nonneg (by positivity) (sub_nonneg.mpr hu)) h.le
        _ = b*(η*(r*s*(r*s-1))) := by ring
        _ ≤ b*(s-t) := mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_left hq he).trans hl) hb
  change b*t ≤ 1
  have hpre : b*s ≤ 1+η*r*(r*s-1) := by
    unfold b
    linarith only [mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr he')]
  linarith only [hpre,hcost]

/-- Appending two steps to an even cycle cannot increase its diagonal. -/
theorem shorter_diagonal {K : C(X × X, ℝ)} (hs : ∀ x y, K (x,y) = K (y,x))
    (hk : ‖operator μ K‖ ≤ 1) (n : ℕ) (x : X) :
    kernelPower μ K (2*(n+1)+1) (x,x) ≤ kernelPower μ K (2*n+1) (x,x) := by
  rw [gram_entry μ hs,gram_entry μ hs, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq,section_succ μ K hs]
  exact pow_le_pow_left₀ (norm_nonneg _) (contract_norm μ hk _) 2

/-- If the probability of a good section is at least r along successive
even cycles, their trace approaches an upper bound of 1/r. The elapsed
length required to reach a fixed tolerance is independent of the initial
trace. The good set may change between cycles. -/
theorem thermal_bridge {K : C(X × X, ℝ)} (hs : ∀ x y, K (x,y) = K (y,x))
    (hk : ‖operator μ K‖ ≤ 1) (hp : ∀ z, 0 ≤ K z)
    {r η : ℝ} (hr : 0 ≤ r) (hη : 0 ≤ η) (hη' : η*r ≤ 1) (n k : ℕ)
    (hgood : ∀ j < k, ∃ G : Set X, MeasurableSet G ∧
      r * diagonal μ (kernelPower μ K (2*(n+j)+1)) ≤ sectionMass μ K (n+j) G ∧
      ∀ x ∈ G, ∀ y ∈ G, η * (‖sectionMap μ K x‖ * ‖sectionMap μ K y‖) ≤
        kernelPower μ K 1 (x,y)) :
    r*(1-(1-η*r)^k) * diagonal μ (kernelPower μ K (2*(n+k)+1)) ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨G,hg,hm,hb⟩ := hgood k (Nat.lt_succ_self _)
    have h0 := sub_nonneg.mpr hη'
    have h1 := sub_le_self (1:ℝ) (mul_nonneg hη hr)
    have h2 := pow_nonneg h0 k
    have hh := sub_nonneg.mpr (pow_le_one₀ h0 h1 (n := k))
    have ht : diagonal μ (kernelPower μ K (2*((n+k)+1)+1)) ≤
        diagonal μ (kernelPower μ K (2*(n+k)+1)) := by
      exact integral_mono (integrable_continuous_fun _ (by fun_prop))
        (integrable_continuous_fun _ (by fun_prop)) (shorter_diagonal μ hs hk _)
    have he := reach hr hη hη' (mul_nonneg hr hh)
      (mul_le_of_le_one_right hr (sub_le_self _ h2))
      (ih fun j hj => hgood j (Nat.lt_succ_of_lt hj))
      (integral_nonneg (fun x => kernelPower_nonneg μ hp _ (x,x))) ht hm
      (bridge_trace μ hs hk hp hg hη hb _)
    rw [show r*(1-(1-η*r)^(k+1)) = (1-η*r)*(r*(1-(1-η*r)^k)) + η*r*r by ring]
    exact he

end Mettapedia.QuantumTheory.YangMills.CompactTransferGap.IntegralKernel
