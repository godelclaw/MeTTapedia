import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedGaussianNoise

/-!
# Uniform bounded remainders of the actual averaged Wilson Gaussian reference

Choose, at each actual sixteen-alias step, the unique branch selected by
nonnegative real parts of the fine covariant phases (with a fixed tie rule).
Every other alias has Maxwell symbol at least two. The raw averaging map
contracts a constant diagonal parameter by at most one quarter.

These facts split the transported bare Maxwell parameter into one retained
pole branch and a nonnegative remainder at most
`(1 - (1/4)^J) / 6`, hence at most `1/6`, for every positive depth `J`.
Adding the exact accumulated kernel noise gives a remainder between
`1/alpha` and `4/(3*alpha) + 1/6`. In particular it lies in `[1/4,1/2]`
when `alpha = 4`.

A separate principal-alias comparison pays the loss relative to the coarse
Maxwell inverse: the transported bare parameter differs from it by a
nonnegative defect at most `1/2`, without growth in depth. Consequently the
complete actual diagonal parameter at `alpha = 4` differs from the coarse
Maxwell inverse by at most `1/3` in norm. At a nonzero covariant mode its
normalized error satisfies `norm (lambda * D - 1) <= lambda / 3`.

All constants precede volume, finite depth and compatible unit Cartan root
phases. The existing index `j` counts `J = j+1` elimination steps. The bare
zero-mode inverse convention remains algebraic zero; the physical harmonic
reference is handled separately. No harmonic covariance is inverted here.

The principal branch can change at phase boundaries. Pointwise bounded
remainders do not establish complex analyticity, spatial covariance decay,
nonlinear Haar response bounds, or a repeatable nonlinear contract.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
noncomputable section
open Finset
open scoped Classical Matrix ComplexOrder
namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedGaussianRemainder
open StrongCouplingCrossing WilsonDyadicGeometry WilsonMaxwellBlock
open SU2WilsonAveragedFourier SU2WilsonAveragedAlias
open SU2WilsonAveragedGaugeCoordinates SU2WilsonAveragedGaugePropagator
open SU2WilsonAveragedPropagatorChain SU2WilsonAveragedGaussianNoise

/-- Canonical square-root branch, with a deterministic tie at zero real part. -/
def principalBit (z : ℂ) : Fin 2 := if 0≤z.re then 0 else 1

lemma principalBit_re (z : ℂ) : 0≤(binaryPhase z (principalBit z)).re := by
  by_cases h : 0≤z.re
  · simp [principalBit,h,binaryPhase]
  · simp [principalBit,h,binaryPhase];linarith

lemma nonprincipalBit_re (z : ℂ) (b : Fin 2) (hb : b≠principalBit z) :
    (binaryPhase z b).re≤0 := by
  by_cases h : 0≤z.re
  · fin_cases b
    · exact False.elim (hb (by simp [principalBit,h]))
    · simpa [binaryPhase] using neg_nonpos.mpr h
  · fin_cases b
    · simpa [binaryPhase] using le_of_not_ge h
    · exact False.elim (hb (by simp [principalBit,h]))

def principalCorner (n : ℕ) (p : Site 4 n) (ζ : Fin 4 → ℂ) : Corner :=
  fun μ=>principalBit (aliasPhase n p ζ μ)

def principalLift {n : ℕ} (ζ : Fin 4 → ℂ) (ψ : AddChar (Site 4 n) ℂ) :
    AddChar (Site 4 (doubleIndex n)) ℂ :=
  let p:=(momentumEquiv n).symm ψ
  momentumChar (doubleIndex n) (aliasMomentum n p (principalCorner n p ζ))

lemma principalLift_momentum (n : ℕ) (p : Site 4 n) (ζ : Fin 4 → ℂ) :
    principalLift ζ (momentumChar n p)=
      momentumChar (doubleIndex n) (aliasMomentum n p (principalCorner n p ζ)) := by
  change momentumChar _ (aliasMomentum n ((momentumEquiv n).symm ((momentumEquiv n) p))
    (principalCorner n ((momentumEquiv n).symm ((momentumEquiv n) p)) ζ))=_
  rw [Equiv.symm_apply_apply]

lemma principalLift_restrict {n : ℕ} (ζ : Fin 4 → ℂ) (ψ : AddChar (Site 4 n) ℂ) :
    restrictChar (principalLift ζ ψ)=ψ := by
  obtain ⟨p,rfl⟩:=(momentumEquiv n).surjective ψ
  change restrictChar (principalLift ζ (momentumChar n p))=momentumChar n p
  rw [principalLift_momentum,aliasMomentum_restrict]

lemma nonprincipal_laplacian {n : ℕ} (ζ : Fin 4 → ℂ) (hζ : ∀μ,‖ζ μ‖=1)
    (ψ : AddChar (Site 4 n) ℂ) (χ : CharFiber n ψ)
    (hχ : χ.val≠principalLift ζ ψ) : (2:ℂ)≤modeLaplacian ζ χ.val := by
  obtain ⟨p,rfl⟩:=(momentumEquiv n).surjective ψ
  obtain ⟨ε,rfl⟩:=(aliasEquiv n p).surjective χ
  change momentumChar (doubleIndex n) (aliasMomentum n p ε)≠principalLift ζ (momentumChar n p) at hχ
  have hε : ε≠principalCorner n p ζ := by
    intro he
    apply hχ
    rw [principalLift_momentum,he]
  obtain ⟨μ,hμ⟩ : ∃μ,ε μ≠principalCorner n p ζ μ := by
    by_contra! h
    exact hε (funext h)
  have hre : (ζ μ*momentumChar (doubleIndex n) (aliasMomentum n p ε) (step μ)).re≤0 := by
    rw [aliasPhase_step]
    exact nonprincipalBit_re _ _ hμ
  have hn : ‖ζ μ*momentumChar (doubleIndex n) (aliasMomentum n p ε) (step μ)‖=1 := by
    rw [norm_mul,hζ,AddChar.norm_apply,one_mul]
  have hs : 2≤‖modeGradient ζ (momentumChar (doubleIndex n) (aliasMomentum n p ε)) μ‖^2 := by
    rw [modeGradient,Complex.norm_sub_one_sq_eq_of_norm_eq_one hn]
    linarith
  have hsum:=single_le_sum (fun ν (_ : ν∈(univ : Finset (Fin 4)))=>
    sq_nonneg (‖modeGradient ζ (momentumChar (doubleIndex n) (aliasMomentum n p ε)) ν‖))
    (mem_univ μ)
  rw [modeLaplacian_eq_normSum]
  exact_mod_cast hs.trans hsum

lemma nonprincipal_bare_le {n : ℕ} (ζ : Fin 4 → ℂ) (hζ : ∀μ,‖ζ μ‖=1)
    (ψ : AddChar (Site 4 n) ℂ) (χ : CharFiber n ψ)
    (hχ : χ.val≠principalLift ζ ψ) (μ : Fin 4) : barePropagator ζ χ.val μ≤(1/2:ℂ) := by
  have h:=nonprincipal_laplacian ζ hζ ψ χ hχ
  have hr : 2≤(modeLaplacian ζ χ.val).re := by
    rw [modeLaplacian_eq_ofReal_re] at h
    exact_mod_cast h
  have hi:=one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) hr
  rw [barePropagator,modeLaplacian_eq_ofReal_re]
  have hiR : ((modeLaplacian ζ χ.val).re)⁻¹≤(1/2:ℝ) := by
    simpa only [one_div] using hi
  have hiC : ((((modeLaplacian ζ χ.val).re)⁻¹:ℝ):ℂ)≤((1/2:ℝ):ℂ) := by
    exact_mod_cast hiR
  convert hiC using 1
  all_goals push_cast
  all_goals ring

def poleStep {n : ℕ} (ζ : Fin 4 → ℂ)
    (D : AddChar (Site 4 (doubleIndex n)) ℂ → Fin 4 → ℂ)
    (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) : ℂ :=
  propagatorStep 0 ζ (fun χ ν=>if χ=principalLift ζ ψ then D χ ν else 0) ψ μ

lemma poleStep_eq {n : ℕ} (ζ : Fin 4 → ℂ)
    (D : AddChar (Site 4 (doubleIndex n)) ℂ → Fin 4 → ℂ)
    (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) :
    poleStep ζ D ψ μ=(1/16:ℂ)*rawSymbol ζ (principalLift ζ ψ) μ*
      D (principalLift ζ ψ) μ*star (rawSymbol ζ (principalLift ζ ψ) μ) := by
  let c : CharFiber n ψ:=⟨principalLift ζ ψ,principalLift_restrict ζ ψ⟩
  have he : (∑χ : CharFiber n ψ,rawSymbol ζ χ.val μ*
      (if χ.val=principalLift ζ ψ then D χ.val μ else 0)*star (rawSymbol ζ χ.val μ))=
        rawSymbol ζ (principalLift ζ ψ) μ*D (principalLift ζ ψ) μ*
          star (rawSymbol ζ (principalLift ζ ψ) μ) := by
    rw [sum_eq_single c]
    · simp [c]
    · intro χ _ hc
      have hn : χ.val≠principalLift ζ ψ:=fun h=>hc (Subtype.ext h)
      simp [hn]
    · simp
  simp only [poleStep,propagatorStep,Complex.ofReal_zero,inv_zero,zero_add]
  rw [he]
  ring

lemma poleStep_nonneg {n : ℕ} (ζ : Fin 4 → ℂ)
    (D : AddChar (Site 4 (doubleIndex n)) ℂ → Fin 4 → ℂ)
    (hD : ∀χ μ,0≤D χ μ) (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) :
    0≤poleStep ζ D ψ μ := by
  apply propagatorStep_zero_nonneg
  intro χ ν
  split_ifs
  · exact hD χ ν
  · rfl

lemma poleStep_le_step {n : ℕ} (ζ : Fin 4 → ℂ)
    (D : AddChar (Site 4 (doubleIndex n)) ℂ → Fin 4 → ℂ)
    (hD : ∀χ μ,0≤D χ μ) (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) :
    poleStep ζ D ψ μ≤propagatorStep 0 ζ D ψ μ := by
  apply propagatorStep_fiber_mono
  intro χ
  split_ifs
  · rfl
  · exact hD χ.val μ

lemma poleStep_mono {n : ℕ} (ζ : Fin 4 → ℂ)
    (D E : AddChar (Site 4 (doubleIndex n)) ℂ → Fin 4 → ℂ)
    (hDE : ∀χ μ,D χ μ≤E χ μ) (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) :
    poleStep ζ D ψ μ≤poleStep ζ E ψ μ := by
  apply propagatorStep_fiber_mono
  intro χ
  split_ifs
  · exact hDE χ.val μ
  · rfl

lemma poleStep_add {n : ℕ} (ζ : Fin 4 → ℂ)
    (D E : AddChar (Site 4 (doubleIndex n)) ℂ → Fin 4 → ℂ) :
    poleStep ζ (D+E)=poleStep ζ D+poleStep ζ E := by
  funext ψ μ
  have he : (fun χ ν=>if χ=principalLift ζ ψ then (D+E) χ ν else 0)=
      (fun χ ν=>if χ=principalLift ζ ψ then D χ ν else 0)+
        (fun χ ν=>if χ=principalLift ζ ψ then E χ ν else 0) := by
    funext χ ν
    by_cases hc : χ=principalLift ζ ψ <;> simp [hc]
  change propagatorStep 0 ζ (fun χ ν=>if χ=principalLift ζ ψ then (D+E) χ ν else 0) ψ μ=_
  rw [he,propagatorStep_add]
  rfl

lemma poleStep_constant_le {n : ℕ} {M : ℝ} (hM : 0≤M)
    (ζ : Fin 4 → ℂ) (hζ : ∀μ,‖ζ μ‖=1) (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) :
    poleStep ζ (fun _ _=>(M:ℂ)) ψ μ≤(M/4:ℝ) :=
  (poleStep_le_step ζ _ (fun _ _=>by exact_mod_cast hM) ψ μ).trans
    (propagatorStep_zero_constant_le hM ζ hζ ψ μ)

lemma step_le_pole_add {n : ℕ} (ζ : Fin 4 → ℂ) (hζ : ∀μ,‖ζ μ‖=1)
    (D : AddChar (Site 4 (doubleIndex n)) ℂ → Fin 4 → ℂ)
    (hD : ∀χ μ,D χ μ≤barePropagator ζ χ μ)
    (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) :
    propagatorStep 0 ζ D ψ μ≤poleStep ζ D ψ μ+(1/8:ℂ) := by
  let P:=fun χ ν=>if χ=principalLift ζ ψ then D χ ν else 0
  let E:=fun (_ : AddChar (Site 4 (doubleIndex n)) ℂ) (_ : Fin 4)=>(1/2:ℂ)
  have he : propagatorStep 0 ζ D ψ μ≤propagatorStep 0 ζ (P+E) ψ μ := by
    apply propagatorStep_fiber_mono
    intro χ
    by_cases hc : χ.val=principalLift ζ ψ
    · change D χ.val μ≤(if χ.val=principalLift ζ ψ then D χ.val μ else 0)+1/2
      rw [ite_eq_left hc]
      exact le_add_of_nonneg_right (by norm_num [Complex.le_def,Complex.div_re,Complex.div_im,Complex.normSq] : (0:ℂ)≤1/2)
    · simpa only [P,E,Pi.add_apply,hc,ite_false,zero_add] using
        (hD χ.val μ).trans (nonprincipal_bare_le ζ hζ ψ χ hc μ)
  have hc:=propagatorStep_zero_constant_le (n:=n) (by norm_num : (0:ℝ)≤1/2) ζ hζ ψ μ
  rw [propagatorStep_add] at he
  have hc' : propagatorStep 0 ζ E ψ μ≤(1/8:ℂ) := by
    convert hc using 1
    all_goals norm_num [E]
  exact he.trans (add_le_add le_rfl hc')

/-- Retain one actual alias at each step, with every original raw filter. -/
def poleFlow (n : ℕ) (u : ℕ → Fin 4 → ℂ) : (j : ℕ) →
    (AddChar (Site 4 (scaleIndex n (j+1))) ℂ → Fin 4 → ℂ) →
    (AddChar (Site 4 n) ℂ → Fin 4 → ℂ)
  | 0,D=>poleStep (fun μ=>(u 1 μ)^2) D
  | j+1,D=>poleFlow n u j (poleStep (fun μ=>(u (j+2) μ)^2) D)

lemma poleFlow_mono (n : ℕ) (u : ℕ → Fin 4 → ℂ) :
    ∀j (D E : AddChar (Site 4 (scaleIndex n (j+1))) ℂ → Fin 4 → ℂ),
      (∀χ μ,D χ μ≤E χ μ) →∀ψ μ,poleFlow n u j D ψ μ≤poleFlow n u j E ψ μ := by
  intro j
  induction j with
  | zero=>intro D E hDE;exact poleStep_mono _ D E hDE
  | succ j ih=>intro D E hDE;exact ih _ _ (poleStep_mono _ D E hDE)

lemma poleFlow_nonneg (n : ℕ) (u : ℕ → Fin 4 → ℂ) :
    ∀j (D : AddChar (Site 4 (scaleIndex n (j+1))) ℂ → Fin 4 → ℂ),
      (∀χ μ,0≤D χ μ) →∀ψ μ,0≤poleFlow n u j D ψ μ := by
  intro j
  induction j with
  | zero=>intro D hD;exact poleStep_nonneg _ D hD
  | succ j ih=>intro D hD;exact ih _ (poleStep_nonneg _ D hD)

lemma poleFlow_add (n : ℕ) (u : ℕ → Fin 4 → ℂ) :
    ∀j (D E : AddChar (Site 4 (scaleIndex n (j+1))) ℂ → Fin 4 → ℂ),
      poleFlow n u j (D+E)=poleFlow n u j D+poleFlow n u j E := by
  intro j
  induction j with
  | zero=>intro D E;exact poleStep_add _ D E
  | succ j ih=>
    intro D E
    simpa only [poleFlow,poleStep_add] using ih
      (poleStep (fun μ=>(u (j+2) μ)^2) D) (poleStep (fun μ=>(u (j+2) μ)^2) E)

lemma poleFlow_constant_le (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) : ∀j {M : ℝ}, 0≤M →
      ∀ψ μ,poleFlow n u j (fun _ _=>(M:ℂ)) ψ μ≤(M*(1/4:ℝ)^(j+1):ℝ) := by
  have hz (k : ℕ) (μ : Fin 4) : ‖(u k μ)^2‖=1 := by rw [norm_pow,hunit,one_pow]
  intro j
  induction j with
  | zero=>
    intro M hM ψ μ
    convert poleStep_constant_le hM _ (hz 1) ψ μ using 1
    all_goals first | rfl | (norm_num [poleFlow]; ring)
  | succ j ih=>
    intro M hM ψ μ
    have hm:=poleFlow_mono n u j _ _ (poleStep_constant_le hM _ (hz (j+2))) ψ μ
    have hi:=ih (M:=M/4) (by positivity) ψ μ
    change poleFlow n u j (poleStep _ _) ψ μ≤_
    refine hm.trans (hi.trans_eq ?_)
    push_cast
    ring

lemma poleFlow_add_constant_le (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (j : ℕ) {M : ℝ} (hM : 0≤M)
    (D E : AddChar (Site 4 (scaleIndex n (j+1))) ℂ → Fin 4 → ℂ)
    (hDE : ∀χ μ,D χ μ≤E χ μ+(M:ℂ)) (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) :
    poleFlow n u j D ψ μ≤poleFlow n u j E ψ μ+(M*(1/4:ℝ)^(j+1):ℝ) := by
  have hm:=poleFlow_mono n u j D (E+(fun _ _=>(M:ℂ))) hDE ψ μ
  rw [poleFlow_add] at hm
  exact hm.trans (add_le_add le_rfl (poleFlow_constant_le n u hunit j hM ψ μ))

def poleError (J : ℕ) : ℝ:=(1/6:ℝ)*(1-(1/4:ℝ)^J)

lemma poleError_succ (J : ℕ) : poleError (J+1)=poleError J+(1/8:ℝ)*(1/4:ℝ)^J := by
  unfold poleError
  rw [pow_succ]
  ring

lemma poleError_le (J : ℕ) : poleError J≤1/6 := by
  unfold poleError
  have h : 0≤(1/4:ℝ)^J:=by positivity
  linarith

/-- Uniform control of all nonprincipal contributions to the actual bare recursion. -/
theorem diagonalFlow_pole_bounds (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ) :
    ∀j (D : AddChar (Site 4 (scaleIndex n (j+1))) ℂ → Fin 4 → ℂ),
      (∀χ μ,0≤D χ μ) → (∀χ μ,D χ μ≤barePropagator (fun ν=>(u (j+1) ν)^2) χ μ) →
      ∀ψ μ,poleFlow n u j D ψ μ≤diagonalFlow n 0 u j D ψ μ ∧
        diagonalFlow n 0 u j D ψ μ≤poleFlow n u j D ψ μ+(poleError (j+1):ℝ) := by
  have hz (k : ℕ) (μ : Fin 4) : ‖(u k μ)^2‖=1:=by rw [norm_pow,hunit,one_pow]
  intro j
  induction j with
  | zero=>
    intro D hD0 hD ψ μ
    constructor
    · exact poleStep_le_step _ D hD0 ψ μ
    · convert step_le_pole_add _ (hz 1) D hD ψ μ using 1
      all_goals norm_num [poleError,poleFlow,diagonalFlow]
  | succ j ih=>
    intro D hD0 hD ψ μ
    let E:=propagatorStep 0 (fun ν=>(u (j+2) ν)^2) D
    let P:=poleStep (fun ν=>(u (j+2) ν)^2) D
    have hE0 : ∀χ ν,0≤E χ ν:=propagatorStep_zero_nonneg _ D hD0
    have hE : ∀χ ν,E χ ν≤barePropagator (fun ν=>(u (j+1) ν)^2) χ ν := by
      intro χ ν
      have ht:=propagatorStep_zero_le_bare _ (hz (j+2)) D hD χ ν
      rw [chargedPhase_compat u hu (j+1)] at ht
      exact ht
    have hi:=ih E hE0 hE ψ μ
    have hPE : ∀χ ν,P χ ν≤E χ ν:=poleStep_le_step _ D hD0
    have hEP : ∀χ ν,E χ ν≤P χ ν+(1/8:ℂ):=step_le_pole_add _ (hz (j+2)) D hD
    constructor
    · exact (poleFlow_mono n u j P E hPE ψ μ).trans hi.1
    · have ht:=poleFlow_add_constant_le n u hunit j (M:=1/8) (by norm_num) E P
        (fun χ ν=>by simpa only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] using hEP χ ν) ψ μ
      change diagonalFlow n 0 u j E ψ μ≤poleFlow n u j P ψ μ+(poleError (j+1+1):ℝ)
      refine hi.2.trans ((add_le_add ht le_rfl).trans_eq ?_)
      rw [poleError_succ (j+1)]
      push_cast
      ring

def barePole (n : ℕ) (u : ℕ → Fin 4 → ℂ) (j : ℕ) :
    AddChar (Site 4 n) ℂ → Fin 4 → ℂ :=
  poleFlow n u j (barePropagator (fun ν=>(u (j+1) ν)^2))

def bareRemainder (n : ℕ) (u : ℕ → Fin 4 → ℂ) (j : ℕ) :
    AddChar (Site 4 n) ℂ → Fin 4 → ℂ :=
  diagonalFlow n 0 u j (barePropagator (fun ν=>(u (j+1) ν)^2))-barePole n u j

theorem bareRemainder_bounds (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ)
    (j : ℕ) (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) :
    0≤bareRemainder n u j ψ μ ∧ bareRemainder n u j ψ μ≤(poleError (j+1):ℝ) := by
  have h:=diagonalFlow_pole_bounds n u hunit hu j _ (barePropagator_nonneg _)
    (fun _ _=>le_rfl) ψ μ
  change 0≤diagonalFlow n 0 u j _ ψ μ-barePole n u j ψ μ ∧
    diagonalFlow n 0 u j _ ψ μ-barePole n u j ψ μ≤_
  constructor
  · exact sub_nonneg.mpr h.1
  · exact sub_le_iff_le_add.mpr (by simpa only [barePole,add_comm] using h.2)

/-- The constant `1/6` precedes volume, depth and compatible unit backgrounds. -/
theorem bareRemainder_uniform (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ)
    (j : ℕ) (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) :
    0≤bareRemainder n u j ψ μ ∧ bareRemainder n u j ψ μ≤(1/6:ℂ) := by
  have h:=bareRemainder_bounds n u hunit hu j ψ μ
  refine ⟨h.1,h.2.trans ?_⟩
  convert Complex.real_le_real.mpr (poleError_le (j+1)) using 1
  all_goals norm_num

def fullRemainder (n : ℕ) (α : ℝ) (u : ℕ → Fin 4 → ℂ) (j : ℕ) :
    AddChar (Site 4 n) ℂ → Fin 4 → ℂ :=
  noiseProfile α (j+1) (fun μ=>(u 0 μ)^2)+bareRemainder n u j

theorem diagonalFlow_bare_pole_decomposition (n : ℕ) (α : ℝ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ) (j : ℕ) :
    diagonalFlow n α u j (barePropagator (fun ν=>(u (j+1) ν)^2))=
      barePole n u j+fullRemainder n α u j := by
  rw [diagonalFlow_noise_decomposition n α u hunit hu j]
  ext ψ μ
  simp only [fullRemainder,bareRemainder,Pi.add_apply,Pi.sub_apply]
  ring

/-- Kernel noise and the nonprincipal bare remainder are both retained explicitly. -/
theorem fullRemainder_bounds {α : ℝ} (hα : 0<α) (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ)
    (j : ℕ) (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) :
    (α:ℂ)⁻¹≤fullRemainder n α u j ψ μ ∧
      fullRemainder n α u j ψ μ≤((4/(3*α)+1/6:ℝ):ℂ) := by
  have hn:=noiseProfile_bounds hα (j+1) (by omega) (fun ν=>(u 0 ν)^2)
    (fun ν=>by rw [norm_pow,hunit,one_pow]) ψ μ
  have hr:=bareRemainder_uniform n u hunit hu j ψ μ
  change _≤noiseProfile _ _ _ _ _+bareRemainder n u j ψ μ ∧
    noiseProfile _ _ _ _ _+bareRemainder n u j ψ μ≤_
  constructor
  · exact hn.1.trans (le_add_of_nonneg_right hr.1)
  · convert add_le_add hn.2 hr.2 using 1
    all_goals push_cast
    all_goals ring

theorem fullRemainder_alpha_four (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ)
    (j : ℕ) (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) :
    (1/4:ℂ)≤fullRemainder n 4 u j ψ μ ∧ fullRemainder n 4 u j ψ μ≤(1/2:ℂ) := by
  convert fullRemainder_bounds (by norm_num : (0:ℝ)<4) n u hunit hu j ψ μ using 1
  all_goals norm_num

private lemma prod_defect_le {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha0 : ∀i∈s,0≤a i) (ha1 : ∀i∈s,a i≤1) :
    1-∏i∈s,a i≤∑i∈s,(1-a i) := by
  induction s using Finset.induction_on with
  | empty=>simp
  | @insert i s hi ih=>
    have ha0' : ∀k∈s,0≤a k:=fun k hk=>ha0 k (mem_insert_of_mem hk)
    have ha1' : ∀k∈s,a k≤1:=fun k hk=>ha1 k (mem_insert_of_mem hk)
    have hprod : ∏k∈s,a k≤1:=prod_le_one₀ ha0' ha1'
    have hm:=mul_nonneg (sub_nonneg.mpr (ha1 i (mem_insert_self _ _))) (sub_nonneg.mpr hprod)
    rw [prod_insert hi,sum_insert hi]
    have h:=ih ha0' ha1'
    nlinarith

private lemma principal_inverse_gap (a : Fin 4 → ℝ)
    (ha0 : ∀i,1/2≤a i) (ha1 : ∀i,a i≤1) (μ : Fin 4)
    (hs : 0<∑i : Fin 4,(1-a i)) :
    (16*((∑i : Fin 4,(1-a i))-(∑i : Fin 4,(1-a i)^2)))⁻¹≤
      ((∏i : Fin 4,a i)*a μ)/(16*(∑i : Fin 4,(1-a i)))+3/8 := by
  let s:=∑i : Fin 4,(1-a i)
  let t:=∑i : Fin 4,(1-a i)^2
  let P:=(∏i : Fin 4,a i)*a μ
  have h0 (i : Fin 4) : 0≤a i:=le_trans (by norm_num) (ha0 i)
  have hd0 (i : Fin 4) : 0≤1-a i:=sub_nonneg.mpr (ha1 i)
  have ht0 : 0≤t:=sum_nonneg (fun _ _=>sq_nonneg _)
  have ht1 : t≤s/2 := by
    have h:=sum_le_sum (fun i (_ : i∈(univ : Finset (Fin 4)))=>
      show (1-a i)^2≤(1-a i)/2 by nlinarith [ha0 i,ha1 i])
    simpa only [t,s,sum_div] using h
  have ht2 : t≤s^2:=by
    simpa only [s,t] using sum_sq_le_sq_sum_of_nonneg (s:=univ) (fun i _=>hd0 i)
  have hp0 : 0≤∏i : Fin 4,a i:=prod_nonneg (fun i _=>h0 i)
  have hp1 : ∏i : Fin 4,a i≤1:=prod_le_one₀ (fun i _=>h0 i) (fun i _=>ha1 i)
  have hP1 : P≤1 := by dsimp only [P];nlinarith [ha1 μ]
  have hdef : 1-P≤2*s := by
    have h:=prod_defect_le univ a (fun i _=>h0 i) (fun i _=>ha1 i)
    have hm:=single_le_sum (fun i (_ : i∈(univ : Finset (Fin 4)))=>hd0 i) (mem_univ μ)
    have hp:=mul_nonneg (sub_nonneg.mpr hp1) (hd0 μ)
    dsimp only [P]
    change 1-∏i : Fin 4,a i≤s at h
    change 1-a μ≤s at hm
    nlinarith
  have hnum : s≤P*(s-t)+6*s*(s-t) := by
    have hPt:=mul_le_mul_of_nonneg_right hP1 ht0
    have hPs:=mul_le_mul_of_nonneg_right hdef hs.le
    have hs':0≤s:=hs.le
    have hst:=mul_le_mul_of_nonneg_left ht1 hs'
    nlinarith
  have hst : 0<s-t:=by linarith
  have hden : 0<16*s*(s-t):=by positivity
  have h:=(div_le_div_iff_of_pos_right hden).mpr hnum
  change (16*(s-t))⁻¹≤P/(16*s)+3/8
  have hs0 : s≠0:=ne_of_gt hs
  convert h using 1
  all_goals first | rfl | (field_simp [hs0,hst.ne'] <;> ring)

private def phaseMean (z : ℂ) : ℝ:=(1+z.re)/2

private lemma phaseMean_bounds {z : ℂ} (hz : ‖z‖=1) (hre : 0≤z.re) :
    1/2≤phaseMean z ∧ phaseMean z≤1 := by
  have h: z.re≤1:=(Complex.re_le_norm z).trans_eq hz
  constructor <;> dsimp only [phaseMean] <;> linarith

private lemma unit_add_sq {z : ℂ} (hz : ‖z‖=1) :
    (1+z)*star (1+z)=((4*phaseMean z:ℝ):ℂ) := by
  have hn : star z*z=1 := by rw [Complex.star_def,Complex.conj_mul',hz];norm_num
  calc
    _=2+z+star z:=by simp only [star_add,star_one];linear_combination hn
    _=_:=by
      apply Complex.ext
      all_goals simp [phaseMean]
      all_goals ring

private lemma unit_sub_norm {z : ℂ} (hz : ‖z‖=1) :
    ‖z-1‖^2=4*(1-phaseMean z) := by
  rw [Complex.norm_sub_one_sq_eq_of_norm_eq_one hz]
  dsimp only [phaseMean]
  ring

private lemma unit_add_norm {z : ℂ} (hz : ‖z‖=1) :
    ‖z+1‖^2=4*phaseMean z := by
  have h:=congrArg Complex.re (unit_add_sq hz)
  rw [Complex.star_def,Complex.mul_conj] at h
  simpa only [←Complex.normSq_eq_norm_sq,Complex.ofReal_re,add_comm] using h

private lemma rawSymbol_sq (n : ℕ) (ζ : Fin 4 → ℂ) (hζ : ∀μ,‖ζ μ‖=1)
    (χ : AddChar (Site 4 (doubleIndex n)) ℂ) (μ : Fin 4) :
    rawSymbol ζ χ μ*star (rawSymbol ζ χ μ)=
      ((4*(∏ν : Fin 4,phaseMean (ζ ν*χ (step ν)))*phaseMean (ζ μ*χ (step μ)):ℝ):ℂ) := by
  let z:=fun ν=>ζ ν*χ (step ν)
  have hz (ν : Fin 4) : ‖z ν‖=1:=by dsimp only [z];rw [norm_mul,hζ,AddChar.norm_apply,one_mul]
  have hp : (∏ν : Fin 4,(1+z ν))*star (∏ν : Fin 4,(1+z ν))=
      (256:ℂ)*((∏ν : Fin 4,phaseMean (z ν):ℝ):ℂ) := by
    rw [star_prod,←prod_mul_distrib]
    simp_rw [unit_add_sq (hz _)]
    push_cast
    rw [prod_mul_distrib]
    norm_num
  have hμ:=unit_add_sq (hz μ)
  rw [rawSymbol_character_product]
  change ((1/16:ℂ)*(∏ν : Fin 4,(1+z ν))*(1+z μ))*
    star ((1/16:ℂ)*(∏ν : Fin 4,(1+z ν))*(1+z μ))=_
  simp only [star_mul,star_div₀,star_one,star_ofNat]
  calc
    _=(1/256:ℂ)*((∏ν : Fin 4,(1+z ν))*star (∏ν : Fin 4,(1+z ν)))*
      ((1+z μ)*star (1+z μ)):=by ring
    _=_:=by rw [hp,hμ];push_cast;ring

private lemma fine_laplacian_phaseMean {n : ℕ} (ζ : Fin 4 → ℂ) (hζ : ∀μ,‖ζ μ‖=1)
    (χ : AddChar (Site 4 (doubleIndex n)) ℂ) :
    modeLaplacian ζ χ=((4*(∑ν : Fin 4,(1-phaseMean (ζ ν*χ (step ν)))):ℝ):ℂ) := by
  have hz (ν : Fin 4) : ‖ζ ν*χ (step ν)‖=1:=by rw [norm_mul,hζ,AddChar.norm_apply,one_mul]
  rw [modeLaplacian_eq_normSum]
  simp only [modeGradient]
  simp_rw [unit_sub_norm (hz _)]
  rw [mul_sum]

private lemma coarse_laplacian_phaseMean {n : ℕ} (ζ : Fin 4 → ℂ) (hζ : ∀μ,‖ζ μ‖=1)
    (χ : AddChar (Site 4 (doubleIndex n)) ℂ) :
    modeLaplacian (fun ν=>(ζ ν)^2) (restrictChar χ)=
      ((16*((∑ν : Fin 4,(1-phaseMean (ζ ν*χ (step ν))))-
        (∑ν : Fin 4,(1-phaseMean (ζ ν*χ (step ν)))^2)):ℝ):ℂ) := by
  have hz (ν : Fin 4) : ‖ζ ν*χ (step ν)‖=1:=by rw [norm_mul,hζ,AddChar.norm_apply,one_mul]
  have hnorm (ν : Fin 4) : ‖modeGradient (fun κ=>(ζ κ)^2) (restrictChar χ) ν‖^2=
      16*((1-phaseMean (ζ ν*χ (step ν)))-(1-phaseMean (ζ ν*χ (step ν)))^2) := by
    change ‖coarseGradient (restrictChar χ) ζ ν‖^2=_
    rw [coarseGradient_alias χ (restrictChar χ) rfl]
    have he : (modeGradient ζ χ ν+1)^2-1=
        (ζ ν*χ (step ν)+1)*(ζ ν*χ (step ν)-1) := by unfold modeGradient;ring
    rw [he,norm_mul,mul_pow,unit_add_norm (hz ν),unit_sub_norm (hz ν)]
    ring
  rw [modeLaplacian_eq_normSum]
  simp_rw [hnorm]
  rw [←mul_sum,sum_sub_distrib]

lemma principalLift_re {n : ℕ} (ζ : Fin 4 → ℂ) (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) :
    0≤(ζ μ*principalLift ζ ψ (step μ)).re := by
  obtain ⟨p,rfl⟩:=(momentumEquiv n).surjective ψ
  change 0≤(ζ μ*principalLift ζ (momentumChar n p) (step μ)).re
  rw [principalLift_momentum,aliasPhase_step]
  exact principalBit_re _

private lemma coarse_bare_le_principal_add {n : ℕ} (ζ : Fin 4 → ℂ) (hζ : ∀μ,‖ζ μ‖=1)
    (χ : AddChar (Site 4 (doubleIndex n)) ℂ) (hre : ∀μ,0≤(ζ μ*χ (step μ)).re) (μ : Fin 4) :
    barePropagator (fun ν=>(ζ ν)^2) (restrictChar χ) μ≤
      (1/16:ℂ)*rawSymbol ζ χ μ*barePropagator ζ χ μ*star (rawSymbol ζ χ μ)+(3/8:ℂ) := by
  by_cases hc : modeGradient (fun ν=>(ζ ν)^2) (restrictChar χ)=0
  · have hl : modeLaplacian (fun ν=>(ζ ν)^2) (restrictChar χ)=0 := by
      simp only [modeLaplacian,hc,Pi.zero_apply,star_zero,mul_zero,sum_const_zero]
    rw [barePropagator,hl,inv_zero]
    have hp : 0≤(1/16:ℂ)*rawSymbol ζ χ μ*barePropagator ζ χ μ*star (rawSymbol ζ χ μ) := by
      have h:=star_right_conjugate_nonneg (barePropagator_nonneg ζ χ μ) (rawSymbol ζ χ μ)
      convert mul_nonneg (show (0:ℂ)≤1/16 by norm_num [Complex.le_def,Complex.div_re,Complex.div_im,Complex.normSq]) h using 1
      all_goals ring
    exact add_nonneg hp (by norm_num [Complex.le_def,Complex.div_re,Complex.div_im,Complex.normSq])
  · let a:=fun ν=>phaseMean (ζ ν*χ (step ν))
    let s:=∑ν : Fin 4,(1-a ν)
    let t:=∑ν : Fin 4,(1-a ν)^2
    let P:=(∏ν : Fin 4,a ν)*a μ
    have hz (ν : Fin 4) : ‖ζ ν*χ (step ν)‖=1:=by rw [norm_mul,hζ,AddChar.norm_apply,one_mul]
    have ha0 (ν : Fin 4) : 1/2≤a ν:=(phaseMean_bounds (hz ν) (hre ν)).1
    have ha1 (ν : Fin 4) : a ν≤1:=(phaseMean_bounds (hz ν) (hre ν)).2
    have hf : modeLaplacian ζ χ=((4*s:ℝ):ℂ):=fine_laplacian_phaseMean ζ hζ χ
    have hcf : modeLaplacian (fun ν=>(ζ ν)^2) (restrictChar χ)=((16*(s-t):ℝ):ℂ):=
      coarse_laplacian_phaseMean ζ hζ χ
    have hfin : modeGradient ζ χ≠0:=fine_gradient_ne_zero χ (restrictChar χ) rfl ζ hc
    have hs : 0<s := by
      have h:=modeLaplacian_pos ζ χ hfin
      rw [hf] at h
      have hr : 0<4*s:=by exact_mod_cast h
      linarith
    have hterm : (1/16:ℂ)*rawSymbol ζ χ μ*barePropagator ζ χ μ*star (rawSymbol ζ χ μ)=
        ((P/(16*s):ℝ):ℂ) := by
      calc
        _=(1/16:ℂ)*(rawSymbol ζ χ μ*star (rawSymbol ζ χ μ))*barePropagator ζ χ μ:=by ring
        _=_:=by
          rw [rawSymbol_sq n ζ hζ χ μ,barePropagator,hf]
          change (1/16:ℂ)*((4*(∏ν : Fin 4,a ν)*a μ:ℝ):ℂ)*((4*s:ℝ):ℂ)⁻¹= ((P/(16*s):ℝ):ℂ)
          dsimp only [P]
          push_cast
          simp only [mul_inv_rev]
          ring
    rw [hterm,barePropagator,hcf]
    have hi:=principal_inverse_gap a ha0 ha1 μ hs
    change (16*(s-t))⁻¹≤P/(16*s)+3/8 at hi
    convert Complex.real_le_real.mpr hi using 1
    all_goals push_cast
    all_goals ring

/-- The principal fine branch pays a bounded loss from the coarse Maxwell inverse. -/
theorem oneStep_bare_defect (n : ℕ) (ζ : Fin 4 → ℂ) (hζ : ∀μ,‖ζ μ‖=1)
    (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) :
    barePropagator (fun ν=>(ζ ν)^2) ψ μ≤
      propagatorStep 0 ζ (barePropagator ζ) ψ μ+(3/8:ℂ) := by
  have h:=coarse_bare_le_principal_add ζ hζ (principalLift ζ ψ) (principalLift_re ζ ψ) μ
  rw [principalLift_restrict,←poleStep_eq] at h
  exact h.trans (add_le_add (poleStep_le_step ζ _ (barePropagator_nonneg ζ) ψ μ) le_rfl)

private lemma zeroFlow_mono (n : ℕ) (u : ℕ → Fin 4 → ℂ) :
    ∀j (D E : AddChar (Site 4 (scaleIndex n (j+1))) ℂ → Fin 4 → ℂ),
      (∀χ μ,D χ μ≤E χ μ) →∀ψ μ,diagonalFlow n 0 u j D ψ μ≤diagonalFlow n 0 u j E ψ μ := by
  intro j
  induction j with
  | zero=>intro D E hDE ψ μ;exact propagatorStep_fiber_mono 0 _ D E ψ μ (fun χ=>hDE χ.val μ)
  | succ j ih=>
    intro D E hDE
    exact ih _ _ (fun ψ μ=>propagatorStep_fiber_mono 0 _ D E ψ μ (fun χ=>hDE χ.val μ))

private lemma zeroFlow_constant_le (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) : ∀j {M : ℝ}, 0≤M →
      ∀ψ μ,diagonalFlow n 0 u j (fun _ _=>(M:ℂ)) ψ μ≤(M*(1/4:ℝ)^(j+1):ℝ) := by
  have hz (k : ℕ) (μ : Fin 4) : ‖(u k μ)^2‖=1 := by rw [norm_pow,hunit,one_pow]
  intro j
  induction j with
  | zero=>
    intro M hM ψ μ
    convert propagatorStep_zero_constant_le hM _ (hz 1) ψ μ using 1
    all_goals first | rfl | (norm_num [diagonalFlow]; ring)
  | succ j ih=>
    intro M hM ψ μ
    have hm:=zeroFlow_mono n u j _ _ (propagatorStep_zero_constant_le hM _ (hz (j+2))) ψ μ
    have hi:=ih (M:=M/4) (by positivity) ψ μ
    change diagonalFlow n 0 u j (propagatorStep _ _ _) ψ μ≤_
    refine hm.trans (hi.trans_eq ?_)
    push_cast
    ring

theorem bare_le_flow_add_defect (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ) :
    ∀j (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4),
      barePropagator (fun ν=>(u 0 ν)^2) ψ μ≤
        diagonalFlow n 0 u j (barePropagator (fun ν=>(u (j+1) ν)^2)) ψ μ+
          ((3*poleError (j+1):ℝ):ℂ) := by
  have hz (k : ℕ) (μ : Fin 4) : ‖(u k μ)^2‖=1 := by rw [norm_pow,hunit,one_pow]
  intro j
  induction j with
  | zero=>
    intro ψ μ
    have h:=oneStep_bare_defect n (fun ν=>(u 1 ν)^2) (hz 1) ψ μ
    rw [chargedPhase_compat u hu 0] at h
    convert h using 1
    all_goals norm_num [poleError,diagonalFlow]
  | succ j ih=>
    intro ψ μ
    let B:=barePropagator (n:=scaleIndex n (j+1)) (fun ν=>(u (j+1) ν)^2)
    let E:=propagatorStep (n:=scaleIndex n (j+1)) 0 (fun ν=>(u (j+2) ν)^2) (barePropagator (fun ν=>(u (j+2) ν)^2))
    have hBE : ∀χ ν,B χ ν≤E χ ν+(3/8:ℂ) := by
      intro χ ν
      have h:=oneStep_bare_defect (scaleIndex n (j+1)) (fun ν=>(u (j+2) ν)^2) (hz (j+2)) χ ν
      rw [chargedPhase_compat u hu (j+1)] at h
      exact h
    have hm:=zeroFlow_mono n u j B (E+(fun _ _=>(3/8:ℂ))) hBE ψ μ
    rw [diagonalFlow_add] at hm
    have hc:=zeroFlow_constant_le n u hunit j (M:=3/8) (by norm_num) ψ μ
    have hm':diagonalFlow n 0 u j B ψ μ≤diagonalFlow n 0 u j E ψ μ+
        (((3/8:ℝ)*(1/4:ℝ)^(j+1):ℝ):ℂ) := by
      apply hm.trans
      apply add_le_add le_rfl
      convert hc using 1
      all_goals norm_num
    change _≤diagonalFlow n 0 u j E ψ μ+((3*poleError (j+1+1):ℝ):ℂ)
    refine (ih ψ μ).trans ((add_le_add hm' le_rfl).trans_eq ?_)
    rw [poleError_succ (j+1)]
    push_cast
    ring

def maxwellDefect (n : ℕ) (u : ℕ → Fin 4 → ℂ) (j : ℕ) :
    AddChar (Site 4 n) ℂ → Fin 4 → ℂ :=
  barePropagator (fun ν=>(u 0 ν)^2)-
    diagonalFlow n 0 u j (barePropagator (fun ν=>(u (j+1) ν)^2))

/-- The actual coarse Maxwell deficit stays bounded at every finite depth. -/
theorem maxwellDefect_bounds (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ)
    (j : ℕ) (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) :
    0≤maxwellDefect n u j ψ μ ∧ maxwellDefect n u j ψ μ≤(1/2:ℂ) := by
  have h0:=diagonalFlow_zero_le_bare n u hunit hu j _ (fun _ _=>le_rfl) ψ μ
  have h1:=bare_le_flow_add_defect n u hunit hu j ψ μ
  change 0≤barePropagator _ ψ μ-diagonalFlow n 0 u j _ ψ μ ∧
    barePropagator _ ψ μ-diagonalFlow n 0 u j _ ψ μ≤_
  refine ⟨sub_nonneg.mpr h0,?_⟩
  have h:=sub_le_iff_le_add.mpr (by simpa only [add_comm] using h1)
  refine h.trans ?_
  convert Complex.real_le_real.mpr (mul_le_mul_of_nonneg_left (poleError_le (j+1)) (by norm_num : (0:ℝ)≤3)) using 1
  all_goals norm_num

theorem diagonalFlow_bare_massless_correction {α : ℝ} (hα : 0<α) (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ)
    (j : ℕ) (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) :
    ((α⁻¹-1/2:ℝ):ℂ)≤diagonalFlow n α u j (barePropagator (fun ν=>(u (j+1) ν)^2)) ψ μ-
        barePropagator (fun ν=>(u 0 ν)^2) ψ μ ∧
      diagonalFlow n α u j (barePropagator (fun ν=>(u (j+1) ν)^2)) ψ μ-
        barePropagator (fun ν=>(u 0 ν)^2) ψ μ≤((4/(3*α):ℝ):ℂ) := by
  have hn:=noiseProfile_bounds hα (j+1) (by omega) (fun ν=>(u 0 ν)^2)
    (fun ν=>by rw [norm_pow,hunit,one_pow]) ψ μ
  have hd:=maxwellDefect_bounds n u hunit hu j ψ μ
  rw [diagonalFlow_noise_decomposition n α u hunit hu j]
  change _≤noiseProfile _ _ _ _ _+diagonalFlow n 0 u j _ ψ μ-barePropagator _ ψ μ ∧
    noiseProfile _ _ _ _ _+diagonalFlow n 0 u j _ ψ μ-barePropagator _ ψ μ≤_
  have he : noiseProfile α (j+1) (fun ν=>(u 0 ν)^2) ψ μ+
      diagonalFlow n 0 u j (barePropagator (fun ν=>(u (j+1) ν)^2)) ψ μ-
        barePropagator (fun ν=>(u 0 ν)^2) ψ μ=
      noiseProfile α (j+1) (fun ν=>(u 0 ν)^2) ψ μ-maxwellDefect n u j ψ μ := by
    dsimp only [maxwellDefect,Pi.sub_apply]
    ring
  rw [he]
  constructor
  · convert sub_le_sub hn.1 hd.2 using 1
    all_goals push_cast
    all_goals ring
  · convert sub_le_sub hn.2 hd.1 using 1
    all_goals push_cast
    all_goals ring

/-- Uniform additive control relative to the actual coarse massless parameter. -/
theorem diagonalFlow_alpha_four_correction_norm (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ)
    (j : ℕ) (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) :
    ‖diagonalFlow n 4 u j (barePropagator (fun ν=>(u (j+1) ν)^2)) ψ μ-
      barePropagator (fun ν=>(u 0 ν)^2) ψ μ‖≤1/3 := by
  let E:=diagonalFlow n 4 u j (barePropagator (fun ν=>(u (j+1) ν)^2)) ψ μ-
    barePropagator (fun ν=>(u 0 ν)^2) ψ μ
  have h:=diagonalFlow_bare_massless_correction (by norm_num : (0:ℝ)<4) n u hunit hu j ψ μ
  have hlo : ((-1/4:ℝ):ℂ)≤E:=by
    convert h.1 using 1
    all_goals norm_num
  have hhi : E≤((1/3:ℝ):ℂ):=by
    convert h.2 using 1
    all_goals norm_num
  have he : E=(E.re:ℂ):=Complex.eq_re_of_ofReal_le hlo
  have hlore : -1/4≤E.re:=by rw [he] at hlo;exact_mod_cast hlo
  have hhire : E.re≤1/3:=by rw [he] at hhi;exact_mod_cast hhi
  change ‖E‖≤1/3
  rw [he,Complex.norm_real,Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith,hhire⟩

/-- The leading infrared normalization is fixed before volume and depth. -/
theorem diagonalFlow_alpha_four_normalization (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀k μ,‖u k μ‖=1) (hu : ∀k μ,(u (k+1) μ)^2=u k μ)
    (j : ℕ) (ψ : AddChar (Site 4 n) ℂ)
    (hd : modeGradient (fun ν=>(u 0 ν)^2) ψ≠0) (μ : Fin 4) :
    ‖modeLaplacian (fun ν=>(u 0 ν)^2) ψ*
      diagonalFlow n 4 u j (barePropagator (fun ν=>(u (j+1) ν)^2)) ψ μ-1‖≤
        (modeLaplacian (fun ν=>(u 0 ν)^2) ψ).re/3 := by
  let L:=modeLaplacian (fun ν=>(u 0 ν)^2) ψ
  let D:=diagonalFlow n 4 u j (barePropagator (fun ν=>(u (j+1) ν)^2)) ψ μ
  have hpos : 0<L:=modeLaplacian_pos _ ψ hd
  have hne : L≠0:=ne_of_gt hpos
  have he : L*D-1=L*(D-barePropagator (fun ν=>(u 0 ν)^2) ψ μ) := by
    change L*D-1=L*(D-L⁻¹)
    rw [mul_sub,mul_inv_cancel₀ hne]
  have hnorm : ‖L‖=L.re := by
    rw [show L=(L.re:ℂ) from modeLaplacian_eq_ofReal_re _ ψ,Complex.norm_real,Real.norm_eq_abs]
    exact abs_of_pos hpos.1
  change ‖L*D-1‖≤L.re/3
  rw [he,norm_mul]
  have h:=mul_le_mul_of_nonneg_left (diagonalFlow_alpha_four_correction_norm n u hunit hu j ψ μ) (norm_nonneg L)
  rw [hnorm] at h
  rw [hnorm]
  simpa only [D,div_eq_mul_inv,one_div,one_mul] using h

#print axioms diagonalFlow_pole_bounds
#print axioms bareRemainder_uniform
#print axioms fullRemainder_bounds
#print axioms maxwellDefect_bounds
#print axioms diagonalFlow_alpha_four_correction_norm
#print axioms diagonalFlow_alpha_four_normalization

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedGaussianRemainder
