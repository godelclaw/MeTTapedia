import Mettapedia.QuantumTheory.YangMills.SU2WilsonBalanced

/-!
# Disappearance of sparse insertions at arbitrary finite depth

An arbitrary sequence of dyadic observations with the two-crossing
marginals gives the original Haar integral for every insertion reading
fewer than seven to the power of the depth many links. The result is
pointwise in the terminal field. All kernels may vary across scales.
-/

set_option autoImplicit false
noncomputable section
open Finset MeasureTheory

namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonBalanced
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonBlockPilot
open SU2WilsonAveragedBlock (Field)
open WilsonLocalResponse (DependsOn)

variable {n : ℕ}

namespace Observation

variable (K : Observation n)

def linear : C(Field (doubleIndex n), ℝ) →ₗ[ℝ] C(Field n, ℝ) where
  toFun := K.step
  map_add' F G := by
    ext V
    have hi (H : C(Field (doubleIndex n), ℝ)) :
        Integrable (fun U => H U * K.kernel.density (V,U)) volume :=
      CompactTransferGap.IntegralKernel.integrable_continuous_fun _ (by fun_prop)
    change (∫ U, (F U + G U) * K.kernel.density (V,U)) =
      (∫ U, F U * K.kernel.density (V,U)) + ∫ U, G U * K.kernel.density (V,U)
    simp_rw [add_mul]
    exact integral_add (hi F) (hi G)
  map_smul' c F := by
    ext V
    change (∫ U, (c * F U) * K.kernel.density (V,U)) = c * ∫ U, F U * K.kernel.density (V,U)
    simp_rw [mul_assoc,integral_const_mul]

lemma linear_apply (F : C(Field (doubleIndex n), ℝ)) : K.linear F = K.step F := rfl

theorem mono {F G : C(Field (doubleIndex n), ℝ)} (h : F ≤ G) :
    K.linear F ≤ K.linear G := by
  intro V
  have hi (H : C(Field (doubleIndex n), ℝ)) :
      Integrable (fun U => H U * K.kernel.density (V,U)) volume :=
    CompactTransferGap.IntegralKernel.integrable_continuous_fun _ (by fun_prop)
  exact integral_mono (hi F) (hi G)
    fun U => mul_le_mul_of_nonneg_right (h U) (K.kernel.positive _).le

end Observation

variable (K : ∀ l, Observation l)

/-- Apply the finest observation first, feeding the entire generated
function into the next observation at every step. -/
def chain (n : ℕ) : (j : ℕ) → C(Field (scaleIndex n j), ℝ) →ₗ[ℝ] C(Field n, ℝ)
  | 0 => LinearMap.id
  | j+1 => (chain n j).comp (K (scaleIndex n j)).linear

theorem chain_one (n j : ℕ) : chain K n j 1 = 1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change chain K n j ((K (scaleIndex n j)).step 1) = 1
    rw [Observation.step_one,ih]

theorem chain_mono (n j : ℕ) : Monotone (chain K n j) := by
  induction j with
  | zero => exact fun _ _ h => h
  | succ j ih => exact fun _ _ h => ih ((K _).mono h)

theorem chain_partition (n j : ℕ) (F : C(Field (scaleIndex n j), ℝ)) :
    (∫ V, chain K n j F V) = ∫ U, F U := by
  induction j with
  | zero => rfl
  | succ j ih =>
    exact (ih _).trans ((K (scaleIndex n j)).partition F)

/-- Every surviving edge requires at least seven distinct edges from
the previous scale. The terminal support is common to all fields. -/
theorem chain_support (n j : ℕ) {E : Finset (Link 4 (scaleIndex n j))}
    {F : C(Field (scaleIndex n j), ℝ)} (hF : DependsOn E F) :
    ∃ B : Finset (Link 4 n), 7^j * B.card ≤ E.card ∧ DependsOn B (chain K n j F) := by
  induction j with
  | zero => exact ⟨E,by rw [pow_zero,one_mul]; exact le_rfl,hF⟩
  | succ j ih =>
    obtain ⟨B,hB,h⟩ := ih ((K (scaleIndex n j)).depends_step hF)
    refine ⟨B,?_,h⟩
    rw [pow_succ',mul_assoc]
    exact (Nat.mul_le_mul_left 7 hB).trans (active_card E)

theorem chain_sparse (n j : ℕ) {E : Finset (Link 4 (scaleIndex n j))}
    {F : C(Field (scaleIndex n j), ℝ)} (hF : DependsOn E F) (h : E.card < 7^j)
    (V : Field n) : chain K n j F V = ∫ U, F U := by
  obtain ⟨B,hB,h'⟩ := chain_support K n j hF
  have hb : B = ∅ := by
    by_contra hn
    have := Nat.mul_le_mul_left (7^j) (card_pos.mpr (nonempty_iff_ne_empty.mpr hn))
    omega
  subst B
  have hc (W : Field n) : chain K n j F W = chain K n j F V := h' W V (by simp)
  rw [← chain_partition K n j F]
  simp [hc]


open SU2BoundaryResponse (plaquetteTrace plaquetteTrace_local)

def source (b : Plaquette 4 n → ℝ) : C(Field n, ℝ) :=
  ∑ p, (-b p) • plaquetteTrace p

/-- Include an arbitrary local observable as well as a spatially
inhomogeneous source. This counts links even across coincident marks. -/
theorem source_moment (n j : ℕ) {E : Finset (Link 4 (scaleIndex n j))}
    {F : C(Field (scaleIndex n j), ℝ)} (hF : DependsOn E F)
    (b : Plaquette 4 (scaleIndex n j) → ℝ) (m : ℕ) (h : E.card + 4*m < 7^j)
    (V : Field n) :
    chain K n j (F * source b ^ m) V = ∫ U, F U * source b U ^ m := by
  induction m generalizing F E with
  | zero =>
    simp only [pow_zero,mul_one]
    exact chain_sparse K n j hF (by omega) V
  | succ m ih =>
    let G (p : Plaquette 4 (scaleIndex n j)) := F * ((-b p) • plaquetteTrace p)
    have hG (p : Plaquette 4 (scaleIndex n j)) : DependsOn (E ∪ support p) (G p) := by
      intro U W he
      have h₁ := hF U W (fun l hl => he l (mem_union_left _ hl))
      have h₂ := plaquetteTrace_local p U W (fun l hl => he l (mem_union_right _ hl))
      simp only [G,ContinuousMap.mul_apply,ContinuousMap.smul_apply,h₁,h₂]
    have hc (p : Plaquette 4 (scaleIndex n j)) : (E ∪ support p).card + 4*m < 7^j := by
      have := card_union_le E (support p)
      have := card_support_le p
      omega
    have hh : F * source b ^ (m+1) = ∑ p, G p * source b ^ m := by
      rw [pow_succ',← mul_assoc,← sum_mul]
      exact congrArg (· * source b ^ m) (mul_sum _ _ _)
    change chain K n j _ V = ∫ U, (F * source b ^ (m+1)) U
    rw [hh,map_sum,ContinuousMap.sum_apply]
    simp_rw [ContinuousMap.sum_apply]
    rw [integral_finsetSum]
    · refine sum_congr rfl fun p _ => ?_
      simpa only [ContinuousMap.mul_apply,ContinuousMap.pow_apply] using ih (hG p) (hc p)
    · exact fun p _ => CompactTransferGap.IntegralKernel.integrable_continuous_fun _
        (G p * source b ^ m).continuous

theorem pure_moment (n j : ℕ) (b : Plaquette 4 (scaleIndex n j) → ℝ)
    (m : ℕ) (h : 4*m < 7^j) (V : Field n) :
    chain K n j (source b ^ m) V = ∫ U, source b U ^ m := by
  have hc : DependsOn (∅ : Finset (Link 4 (scaleIndex n j)))
      (1 : C(Field (scaleIndex n j), ℝ)) := fun _ _ _ => rfl
  simpa only [one_mul,ContinuousMap.one_apply] using
    source_moment K n j hc b m (by simpa) V

end Mettapedia.QuantumTheory.YangMills.SU2WilsonBalanced
