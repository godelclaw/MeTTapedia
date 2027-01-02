import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedHarmonicReference
/-!
# Complete diagonal propagator recursion for the actual Wilson tangent

The actual sixteen-character fibers define a diagonal propagator transport.
Its weighted gauge projection is the generated Wilson precision at nonzero
coarse covariant modes. Every fine character occurs once, so the actual
conditional determinants telescope through arbitrary finite depth. The
initial Maxwell factors, all alpha powers, and the final coarse gauge factor
remain explicit.

A nontrivial global charged holonomy ensures nonzero covariant modes at every
finer scale. The side-three calibration satisfies this condition. The exact
normalized Haar free energy has the resulting Gaussian limit at fixed finite
volume and depth. A separate harmonic calculation gives the exact identity
reference, including one factor of one sixteenth per integration step. The
physical zero symbol is retained and its massless Maxwell mode is never
inverted. No sign, uniform nonlinear finite-beta error, or exchange of limits
is asserted.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
noncomputable section
open Finset Filter Set
open scoped Classical Matrix ComplexOrder Topology
namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedPropagatorChain
open StrongCouplingCrossing WilsonDyadicGeometry WilsonMaxwellBlock
open SU2WilsonAveragedFourier SU2WilsonAveragedAlias
open SU2WilsonAveragedGaugeCoordinates SU2WilsonAveragedGaugePropagator SU2WilsonAveragedHarmonicReference

abbrev CharFiber (n : ℕ) (ψ : AddChar (Site 4 n) ℂ) :=
  {χ : AddChar (Site 4 (doubleIndex n)) ℂ // restrictChar χ=ψ}

/-- Full raw-average Gaussian transport, with all sixteen fine characters. -/
def propagatorStep {n : ℕ} (α : ℝ) (ζ : Fin 4 → ℂ)
    (D : AddChar (Site 4 (doubleIndex n)) ℂ → Fin 4 → ℂ)
    (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) : ℂ:=
  (α:ℂ)⁻¹+(1/16:ℂ)*∑χ : CharFiber n ψ,rawSymbol ζ χ.val μ*D χ.val μ*star (rawSymbol ζ χ.val μ)

lemma propagatorStep_momentum (n : ℕ) (α : ℝ) (ζ : Fin 4 → ℂ)
    (D : AddChar (Site 4 (doubleIndex n)) ℂ → Fin 4 → ℂ) (p : Site 4 n) (μ : Fin 4) :
    propagatorStep α ζ D (momentumChar n p) μ=
      (α:ℂ)⁻¹+rawAliasVariance n p ζ
        (fun e=>D (momentumChar (doubleIndex n) (aliasMomentum n p e.1)) e.2) μ := by
  have h:=Equiv.sum_comp (aliasEquiv n p)
    (fun χ : CharFiber n (momentumChar n p)=>rawSymbol ζ χ.val μ*D χ.val μ*star (rawSymbol ζ χ.val μ))
  unfold propagatorStep rawAliasVariance
  rw [←h]
  rfl

lemma propagatorStep_pos {n : ℕ} {α : ℝ} (hα : 0<α) (ζ : Fin 4 → ℂ)
    (D : AddChar (Site 4 (doubleIndex n)) ℂ → Fin 4 → ℂ)
    (hD : ∀χ μ,0<D χ μ) (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) :
    0<propagatorStep α ζ D ψ μ := by
  apply add_pos_of_pos_of_nonneg (inv_pos.mpr (Complex.zero_lt_real.mpr hα))
  apply mul_nonneg (by norm_num [Complex.le_def,Complex.div_re,Complex.div_im,Complex.normSq] : (0:ℂ)≤1/16)
  exact sum_nonneg (fun χ _=>star_right_conjugate_nonneg (hD χ.val μ).le _)

def precisionFamily {n : ℕ} (ζ : Fin 4 → ℂ)
    (D : AddChar (Site 4 n) ℂ → Fin 4 → ℂ) (ψ : AddChar (Site 4 n) ℂ) : Matrix (Fin 4) (Fin 4) ℂ:=
  modePrecision (modeGradient ζ ψ) (fun μ=>(D ψ μ)⁻¹)

lemma coarseGradient_eq_mode {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ) :
    coarseGradient ψ ζ=modeGradient (fun μ=>(ζ μ)^2) ψ := rfl

/-- The actual generated Wilson precision agrees with the diagonal recursion
at every nonzero coarse covariant mode. -/
theorem generated_precisionFamily {n : ℕ} {α : ℝ} (hα : 0<α) (ζ : Fin 4 → ℂ)
    (hζ : ∀μ,‖ζ μ‖=1) (D : AddChar (Site 4 (doubleIndex n)) ℂ → Fin 4 → ℂ)
    (hD : ∀χ μ,0<D χ μ) (ψ : AddChar (Site 4 n) ℂ)
    (hd : coarseGradient ψ ζ≠0) :
    generatedSymbol α ζ (precisionFamily ζ D) ψ=
      precisionFamily (fun μ=>(ζ μ)^2) (propagatorStep α ζ D) ψ := by
  obtain ⟨p,hp⟩:=(momentumEquiv n).surjective ψ
  change momentumChar n p=ψ at hp
  subst ψ
  unfold precisionFamily
  have h:=actual_generated_precision n p ζ hζ (fun χ μ=>(D χ μ)⁻¹)
    (fun χ μ=>inv_pos.mpr (hD χ μ)) hd hα
  dsimp only at h
  simpa only [precisionFamily,inv_inv,←propagatorStep_momentum,coarseGradient_eq_mode] using h

lemma prod_alias_factors (n : ℕ) (f : AddChar (Site 4 (doubleIndex n)) ℂ → ℂ) :
    (∏p : Site 4 n,∏ε : Corner,f (momentumChar (doubleIndex n) (aliasMomentum n p ε)))=
      ∏χ : AddChar (Site 4 (doubleIndex n)) ℂ,f χ := by
  have he (p : Site 4 n) : (∏ε : Corner,f (momentumChar (doubleIndex n) (aliasMomentum n p ε)))=
      ∏χ : CharFiber n (momentumChar n p),f χ.val:=
    Equiv.prod_comp (aliasEquiv n p) (fun χ=>f χ.val)
  simp_rw [he]
  have h:=Equiv.prod_comp (momentumEquiv n)
    (fun ψ : AddChar (Site 4 n) ℂ=>∏χ : CharFiber n ψ,f χ.val)
  change (∏p : Site 4 n,∏χ : CharFiber n (momentumChar n p),f χ.val)=
    (∏ψ : AddChar (Site 4 n) ℂ,∏χ : CharFiber n ψ,f χ.val) at h
  exact h.trans (Fintype.prod_fiberwise restrictChar f)

/-- A local determinant factor identity without dividing by an intermediate
Feynman or gauge determinant. -/
theorem conditional_det_factor (n : ℕ) (p : Site 4 n) {α : ℝ} (hα : 0<α)
    (ζ : Fin 4 → ℂ) (hζ : ∀μ,‖ζ μ‖=1)
    (D : AddChar (Site 4 (doubleIndex n)) ℂ → Fin 4 → ℂ) (hD : ∀χ μ,0<D χ μ)
    (hd : coarseGradient (momentumChar n p) ζ≠0) :
    (cellConditional (momentumChar n p) α ζ (precisionFamily ζ D)).det*
      (∏ε : Corner,modeDetFactor
        (modeGradient ζ (momentumChar (doubleIndex n) (aliasMomentum n p ε)))
        (D (momentumChar (doubleIndex n) (aliasMomentum n p ε))))=
      (α:ℂ)^4*modeDetFactor (modeGradient (fun μ=>(ζ μ)^2) (momentumChar n p))
        (propagatorStep α ζ D (momentumChar n p)) := by
  let Dloc:=fun e : Corner × Fin 4=>D (momentumChar (doubleIndex n) (aliasMomentum n p e.1)) e.2
  let wloc:=fun e : Corner × Fin 4=>(Dloc e)⁻¹
  let C:=fun μ=>(α:ℂ)⁻¹+rawAliasVariance n p ζ Dloc μ
  have hstep : propagatorStep α ζ D (momentumChar n p)=C := by
    funext μ
    exact propagatorStep_momentum n α ζ D p μ
  have hC : ∀μ,C μ≠0 := by
    intro μ
    rw [←hstep]
    exact ne_of_gt (propagatorStep_pos hα ζ D hD _ μ)
  have hc:=modeDetFactor_eq (coarseGradient (momentumChar n p) ζ) C hC
  have hf : (∏ε : Corner,modeDetFactor
        (modeGradient ζ (momentumChar (doubleIndex n) (aliasMomentum n p ε)))
        (D (momentumChar (doubleIndex n) (aliasMomentum n p ε))))=
      (∏ε : Corner,aliasGaugeWeight n p ζ wloc ε)*(∏e : Corner × Fin 4,Dloc e) := by
    simp_rw [modeDetFactor_eq _ _ (fun μ=>ne_of_gt (hD _ μ))]
    rw [prod_mul_distrib,Fintype.prod_prod_type]
    change _=(∏ε : Corner,aliasGaugeWeight n p ζ wloc ε)*(∏ε : Corner,∏μ : Fin 4,Dloc (ε,μ))
    dsimp only [aliasGaugeWeight,wloc,Dloc]
    ring
  have hcancel : (∏e : Corner × Fin 4,(Dloc e)⁻¹)*(∏e : Corner × Fin 4,Dloc e)=1 := by
    rw [←prod_mul_distrib]
    have he : (fun e : Corner × Fin 4=>(Dloc e)⁻¹*Dloc e)=fun _=>1 := by
      funext e
      exact inv_mul_cancel₀ (ne_of_gt (hD _ _))
    rw [he]
    simp only [prod_const_one]
  have h:=actual_conditional_determinant n p ζ hζ (fun χ μ=>(D χ μ)⁻¹)
    (fun χ μ=>inv_pos.mpr (hD χ μ)) hd hα
  dsimp only at h
  simp only [inv_inv] at h
  change (∏ε : Corner,aliasGaugeWeight n p ζ wloc ε)*
      (cellConditional (momentumChar n p) α ζ (precisionFamily ζ D)).det=
    (∏e : Corner × Fin 4,(Dloc e)⁻¹)*(α:ℂ)^4*(∏μ,C μ)*
      (∑μ : Fin 4,star (coarseGradient (momentumChar n p) ζ μ)*(C μ)⁻¹*
        coarseGradient (momentumChar n p) ζ μ) at h
  have h' : (∏ε : Corner,aliasGaugeWeight n p ζ wloc ε)*
      (cellConditional (momentumChar n p) α ζ (precisionFamily ζ D)).det=
      (∏e : Corner × Fin 4,(Dloc e)⁻¹)*(α:ℂ)^4*
        modeDetFactor (coarseGradient (momentumChar n p) ζ) C := by
    rw [h,hc]
    ring
  calc
    _=((∏ε : Corner,aliasGaugeWeight n p ζ wloc ε)*
        (cellConditional (momentumChar n p) α ζ (precisionFamily ζ D)).det)*
          (∏e : Corner × Fin 4,Dloc e):=by rw [hf];ring
    _=((∏e : Corner × Fin 4,(Dloc e)⁻¹)*(α:ℂ)^4*
        modeDetFactor (coarseGradient (momentumChar n p) ζ) C)*(∏e : Corner × Fin 4,Dloc e):=by rw [h']
    _=(α:ℂ)^4*modeDetFactor (modeGradient (fun μ=>(ζ μ)^2) (momentumChar n p))
        (propagatorStep α ζ D (momentumChar n p)):=by
      rw [hstep,←coarseGradient_eq_mode]
      calc
        _=((∏e : Corner × Fin 4,(Dloc e)⁻¹)*(∏e : Corner × Fin 4,Dloc e))*
          ((α:ℂ)^4*modeDetFactor (coarseGradient (momentumChar n p) ζ) C):=by ring
        _=_:=by rw [hcancel,one_mul]


def factorProduct {n : ℕ} (ζ : Fin 4 → ℂ)
    (D : AddChar (Site 4 n) ℂ → Fin 4 → ℂ) : ℂ:=
  ∏ψ : AddChar (Site 4 n) ℂ,modeDetFactor (modeGradient ζ ψ) (D ψ)

/-- Every fine character occurs once in the complete determinant factor. -/
theorem step_determinant_product {n : ℕ} {α : ℝ} (hα : 0<α)
    (ζ : Fin 4 → ℂ) (hζ : ∀μ,‖ζ μ‖=1)
    (D : AddChar (Site 4 (doubleIndex n)) ℂ → Fin 4 → ℂ) (hD : ∀χ μ,0<D χ μ)
    (hd : ∀ψ : AddChar (Site 4 n) ℂ,coarseGradient ψ ζ≠0) :
    (∏ψ : AddChar (Site 4 n) ℂ,(cellConditional ψ α ζ (precisionFamily ζ D)).det)*
      factorProduct ζ D=
      (α:ℂ)^(4*Fintype.card (AddChar (Site 4 n) ℂ))*
        factorProduct (fun μ=>(ζ μ)^2) (propagatorStep α ζ D) := by
  have h : (∏p : Site 4 n,
      (cellConditional (momentumChar n p) α ζ (precisionFamily ζ D)).det*
        (∏ε : Corner,modeDetFactor
          (modeGradient ζ (momentumChar (doubleIndex n) (aliasMomentum n p ε)))
          (D (momentumChar (doubleIndex n) (aliasMomentum n p ε)))))=
      ∏p : Site 4 n,(α:ℂ)^4*modeDetFactor
        (modeGradient (fun μ=>(ζ μ)^2) (momentumChar n p))
        (propagatorStep α ζ D (momentumChar n p)) := by
    apply prod_congr rfl
    intro p _
    exact conditional_det_factor n p hα ζ hζ D hD (hd _)
  rw [prod_mul_distrib,prod_mul_distrib,
    prod_alias_factors n (fun χ=>modeDetFactor (modeGradient ζ χ) (D χ))] at h
  have hH:=Equiv.prod_comp (momentumEquiv n)
    (fun ψ : AddChar (Site 4 n) ℂ=>(cellConditional ψ α ζ (precisionFamily ζ D)).det)
  have hF:=Equiv.prod_comp (momentumEquiv n)
    (fun ψ : AddChar (Site 4 n) ℂ=>modeDetFactor (modeGradient (fun μ=>(ζ μ)^2) ψ)
      (propagatorStep α ζ D ψ))
  change (∏p : Site 4 n,(cellConditional (momentumChar n p) α ζ (precisionFamily ζ D)).det)=_ at hH
  change (∏p : Site 4 n,modeDetFactor (modeGradient (fun μ=>(ζ μ)^2) (momentumChar n p))
    (propagatorStep α ζ D (momentumChar n p)))=_ at hF
  rw [hH,hF,prod_const,card_univ,←pow_mul] at h
  rw [←Fintype.card_congr (momentumEquiv n)]
  exact h

/-- The coarsest nonzero covariant mode condition propagates to every finer
alias under compatible roots. -/
theorem finer_gradient_nonzero (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hu : ∀k μ,(u (k+1) μ)^2=u k μ)
    (h0 : ∀ψ : AddChar (Site 4 n) ℂ,modeGradient (fun μ=>(u 0 μ)^2) ψ≠0) :
    ∀j (ψ : AddChar (Site 4 (scaleIndex n j)) ℂ),modeGradient (fun μ=>(u j μ)^2) ψ≠0 := by
  intro j
  induction j with
  | zero=>exact h0
  | succ j ih=>
    intro χ
    have he : (fun μ=>((u (j+1) μ)^2)^2)=(fun μ=>(u j μ)^2):=by
      funext μ
      rw [hu j μ]
    have hd : coarseGradient (restrictChar χ) (fun μ=>(u (j+1) μ)^2)≠0 := by
      rw [coarseGradient_eq_mode,he]
      exact ih (restrictChar χ)
    exact fine_gradient_ne_zero χ _ rfl _ hd

def diagonalFlow (n : ℕ) (α : ℝ) (u : ℕ → Fin 4 → ℂ) : (j : ℕ) →
    (AddChar (Site 4 (scaleIndex n (j+1))) ℂ → Fin 4 → ℂ) →
    (AddChar (Site 4 n) ℂ → Fin 4 → ℂ)
  | 0,D=>propagatorStep α (fun μ=>(u 1 μ)^2) D
  | j+1,D=>diagonalFlow n α u j (propagatorStep α (fun μ=>(u (j+2) μ)^2) D)

lemma diagonalFlow_pos (n : ℕ) {α : ℝ} (hα : 0<α) (u : ℕ → Fin 4 → ℂ) :
    ∀j (D : AddChar (Site 4 (scaleIndex n (j+1))) ℂ → Fin 4 → ℂ),
      (∀χ μ,0<D χ μ) → ∀ψ μ,0<diagonalFlow n α u j D ψ μ := by
  intro j
  induction j with
  | zero=>intro D hD;exact propagatorStep_pos hα _ D hD
  | succ j ih=>intro D hD;exact ih _ (propagatorStep_pos hα _ D hD)

/-- Number of conditional Fourier cells in the actual finite elimination
history. Each such cell contributes four powers of alpha. -/
def historyCellCount (n : ℕ) : ℕ → ℕ
  | 0=>Fintype.card (AddChar (Site 4 n) ℂ)
  | j+1=>Fintype.card (AddChar (Site 4 (scaleIndex n (j+1))) ℂ)+historyCellCount n j



lemma chargedPhase_compat (u : ℕ → Fin 4 → ℂ) (hu : ∀k μ,(u (k+1) μ)^2=u k μ) (k : ℕ) :
    (fun μ=>((u (k+1) μ)^2)^2)=(fun μ=>(u k μ)^2) := by
  funext μ
  rw [hu k μ]

lemma all_coarse_gradient_nonzero (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hu : ∀k μ,(u (k+1) μ)^2=u k μ)
    (h0 : ∀ψ : AddChar (Site 4 n) ℂ,modeGradient (fun μ=>(u 0 μ)^2) ψ≠0) (k : ℕ)
    (ψ : AddChar (Site 4 (scaleIndex n k)) ℂ) :
    coarseGradient ψ (fun μ=>(u (k+1) μ)^2)≠0 := by
  rw [coarseGradient_eq_mode,chargedPhase_compat u hu k]
  exact finer_gradient_nonzero n u hu h0 k ψ

/-- Exact finite-depth telescope for the actual conditional determinant
product. Every intermediate gauge factor cancels through the complete fine
character fibers; the final coarse factor remains. -/
theorem symbolProduct_diagonalFlow (n : ℕ) {α : ℝ} (hα : 0<α)
    (u : ℕ → Fin 4 → ℂ) (hunit : ∀k μ,‖u k μ‖=1)
    (hu : ∀k μ,(u (k+1) μ)^2=u k μ)
    (h0 : ∀ψ : AddChar (Site 4 n) ℂ,modeGradient (fun μ=>(u 0 μ)^2) ψ≠0) :
    ∀j (D : AddChar (Site 4 (scaleIndex n (j+1))) ℂ → Fin 4 → ℂ), (∀χ μ,0<D χ μ) →
      symbolProduct n α u j (precisionFamily (fun μ=>(u (j+1) μ)^2) D)*
        factorProduct (fun μ=>(u (j+1) μ)^2) D=
        (α:ℂ)^(4*historyCellCount n j)*factorProduct (fun μ=>(u 0 μ)^2) (diagonalFlow n α u j D) := by
  have hζ (k : ℕ) (μ : Fin 4) : ‖(u k μ)^2‖=1:=by rw [norm_pow,hunit,pow_two,one_mul]
  intro j
  induction j with
  | zero=>
    intro D hD
    have h:=step_determinant_product hα (fun μ=>(u 1 μ)^2) (hζ 1) D hD
      (all_coarse_gradient_nonzero n u hu h0 0)
    rw [chargedPhase_compat u hu 0] at h
    exact h
  | succ j ih=>
    intro D hD
    let Dnext:=propagatorStep α (fun μ=>(u (j+2) μ)^2) D
    have hDnext : ∀χ μ,0<Dnext χ μ:=propagatorStep_pos hα _ D hD
    have hGen : generatedSymbol α (fun μ=>(u (j+2) μ)^2)
        (precisionFamily (fun μ=>(u (j+2) μ)^2) D)=
        precisionFamily (fun μ=>(u (j+1) μ)^2) Dnext := by
      funext ψ
      rw [generated_precisionFamily hα _ (hζ (j+2)) D hD ψ
        (all_coarse_gradient_nonzero n u hu h0 (j+1) ψ),chargedPhase_compat u hu (j+1)]
    let P:=∏ψ : AddChar (Site 4 (scaleIndex n (j+1))) ℂ,
      (cellConditional ψ α (fun μ=>(u (j+2) μ)^2)
        (precisionFamily (fun μ=>(u (j+2) μ)^2) D)).det
    have hstep : P*factorProduct (fun μ=>(u (j+2) μ)^2) D=
        (α:ℂ)^(4*Fintype.card (AddChar (Site 4 (scaleIndex n (j+1))) ℂ))*
          factorProduct (fun μ=>(u (j+1) μ)^2) Dnext := by
      have h:=step_determinant_product hα (fun μ=>(u (j+2) μ)^2) (hζ (j+2)) D hD
        (all_coarse_gradient_nonzero n u hu h0 (j+1))
      rw [chargedPhase_compat u hu (j+1)] at h
      exact h
    have ht:=ih Dnext hDnext
    simp only [symbolProduct]
    rw [hGen]
    change (P*symbolProduct n α u j (precisionFamily (fun μ=>(u (j+1) μ)^2) Dnext))*
        factorProduct (fun μ=>(u (j+2) μ)^2) D=
      (α:ℂ)^(4*historyCellCount n (j+1))*factorProduct (fun μ=>(u 0 μ)^2)
        (diagonalFlow n α u j Dnext)
    calc
      _=symbolProduct n α u j (precisionFamily (fun μ=>(u (j+1) μ)^2) Dnext)*
        (P*factorProduct (fun μ=>(u (j+2) μ)^2) D):=by ring
      _=symbolProduct n α u j (precisionFamily (fun μ=>(u (j+1) μ)^2) Dnext)*
        ((α:ℂ)^(4*Fintype.card (AddChar (Site 4 (scaleIndex n (j+1))) ℂ))*
          factorProduct (fun μ=>(u (j+1) μ)^2) Dnext):=by rw [hstep]
      _=(α:ℂ)^(4*Fintype.card (AddChar (Site 4 (scaleIndex n (j+1))) ℂ))*
        (symbolProduct n α u j (precisionFamily (fun μ=>(u (j+1) μ)^2) Dnext)*
          factorProduct (fun μ=>(u (j+1) μ)^2) Dnext):=by ring
      _=(α:ℂ)^(4*Fintype.card (AddChar (Site 4 (scaleIndex n (j+1))) ℂ))*
        ((α:ℂ)^(4*historyCellCount n j)*factorProduct (fun μ=>(u 0 μ)^2) (diagonalFlow n α u j Dnext)):=by rw [ht]
      _=_:=by rw [←mul_assoc,←pow_add,←Nat.mul_add];rfl



lemma historyCellCount_eq_sum (n j : ℕ) :
    historyCellCount n j=∑k ∈ range (j+1),Fintype.card (Site 4 (scaleIndex n k)) := by
  induction j with
  | zero=>simp [historyCellCount,AddChar.card_eq,scaleIndex]
  | succ j ih=>
    rw [historyCellCount,ih,AddChar.card_eq]
    conv_rhs => rw [sum_range_succ]
    exact Nat.add_comm _ _

def barePropagator {n : ℕ} (ζ : Fin 4 → ℂ) (ψ : AddChar (Site 4 n) ℂ) (_ : Fin 4) : ℂ:=
  (modeLaplacian ζ ψ)⁻¹

lemma barePropagator_pos {n : ℕ} (ζ : Fin 4 → ℂ)
    (hd : ∀ψ : AddChar (Site 4 n) ℂ,modeGradient ζ ψ≠0) :
    ∀ψ μ,0<barePropagator (n:=n) ζ ψ μ:=fun ψ _=>inv_pos.mpr (modeLaplacian_pos ζ ψ (hd ψ))

lemma precisionFamily_bare {n : ℕ} (ζ : Fin 4 → ℂ)
    (hd : ∀ψ : AddChar (Site 4 n) ℂ,modeGradient ζ ψ≠0) :
    precisionFamily ζ (barePropagator (n:=n) ζ)=maxwellSymbol ζ := by
  funext ψ
  simp only [precisionFamily,barePropagator,inv_inv]
  exact modePrecision_maxwell ζ ψ (hd ψ)

lemma factorProduct_bare {n : ℕ} (ζ : Fin 4 → ℂ)
    (hd : ∀ψ : AddChar (Site 4 n) ℂ,modeGradient ζ ψ≠0) :
    factorProduct ζ (barePropagator (n:=n) ζ)=∏ψ : AddChar (Site 4 n) ℂ,((modeLaplacian ζ ψ)^2)⁻¹ := by
  apply prod_congr rfl
  intro ψ _
  exact modeDetFactor_bare ζ ψ (hd ψ)

lemma factorProduct_bare_cancel {n : ℕ} (ζ : Fin 4 → ℂ)
    (hd : ∀ψ : AddChar (Site 4 n) ℂ,modeGradient ζ ψ≠0) :
    factorProduct ζ (barePropagator (n:=n) ζ)*(∏ψ : AddChar (Site 4 n) ℂ,(modeLaplacian ζ ψ)^2)=1 := by
  rw [factorProduct_bare ζ hd,←prod_mul_distrib]
  apply prod_eq_one
  intro ψ _
  exact inv_mul_cancel₀ (pow_ne_zero _ (ne_of_gt (modeLaplacian_pos ζ ψ (hd ψ))))

/-- Complete finite-depth Wilson determinant, initialized with the actual
Maxwell symbol. The formula retains the finest Laplacian factors, all four
alpha powers per conditional cell, and the final weighted gauge factor. -/
theorem symbolProduct_bare_diagonalFlow (n : ℕ) {α : ℝ} (hα : 0<α)
    (u : ℕ → Fin 4 → ℂ) (hunit : ∀k μ,‖u k μ‖=1)
    (hu : ∀k μ,(u (k+1) μ)^2=u k μ)
    (h0 : ∀ψ : AddChar (Site 4 n) ℂ,modeGradient (fun μ=>(u 0 μ)^2) ψ≠0) (j : ℕ) :
    symbolProduct n α u j (maxwellSymbol (fun μ=>(u (j+1) μ)^2))=
      (α:ℂ)^(4*historyCellCount n j)*
        (∏ψ : AddChar (Site 4 (scaleIndex n (j+1))) ℂ,(modeLaplacian (fun μ=>(u (j+1) μ)^2) ψ)^2)*
          factorProduct (fun μ=>(u 0 μ)^2)
            (diagonalFlow n α u j (barePropagator (n:=scaleIndex n (j+1)) (fun μ=>(u (j+1) μ)^2))) := by
  have hd:=finer_gradient_nonzero n u hu h0 (j+1)
  have h:=symbolProduct_diagonalFlow n hα u hunit hu h0 j
    (barePropagator (n:=scaleIndex n (j+1)) (fun μ=>(u (j+1) μ)^2)) (barePropagator_pos _ hd)
  rw [precisionFamily_bare _ hd] at h
  have hc:=factorProduct_bare_cancel (fun μ=>(u (j+1) μ)^2) hd
  calc
    _=symbolProduct n α u j (maxwellSymbol (fun μ=>(u (j+1) μ)^2))*
        (factorProduct (fun μ=>(u (j+1) μ)^2) (barePropagator (n:=scaleIndex n (j+1)) (fun μ=>(u (j+1) μ)^2))*
          (∏ψ : AddChar (Site 4 (scaleIndex n (j+1))) ℂ,(modeLaplacian (fun μ=>(u (j+1) μ)^2) ψ)^2)):=by rw [hc,mul_one]
    _=(symbolProduct n α u j (maxwellSymbol (fun μ=>(u (j+1) μ)^2))*
        factorProduct (fun μ=>(u (j+1) μ)^2) (barePropagator (n:=scaleIndex n (j+1)) (fun μ=>(u (j+1) μ)^2)))*
          (∏ψ : AddChar (Site 4 (scaleIndex n (j+1))) ℂ,(modeLaplacian (fun μ=>(u (j+1) μ)^2) ψ)^2):=by ring
    _=((α:ℂ)^(4*historyCellCount n j)*factorProduct (fun μ=>(u 0 μ)^2)
        (diagonalFlow n α u j (barePropagator (n:=scaleIndex n (j+1)) (fun μ=>(u (j+1) μ)^2))))*
          (∏ψ : AddChar (Site 4 (scaleIndex n (j+1))) ℂ,(modeLaplacian (fun μ=>(u (j+1) μ)^2) ψ)^2):=by rw [h]
    _=_:=by ring

/-- Closed form of the complete determinant at nonzero covariant modes.
Its equality with the actual determinant requires the hypotheses below. -/
def diagonalDeterminant (n : ℕ) (α : ℝ) (u : ℕ → Fin 4 → ℂ) (j : ℕ) : ℂ:=
  (α:ℂ)^(4*historyCellCount n j)*
    (∏ψ : AddChar (Site 4 (scaleIndex n (j+1))) ℂ,(modeLaplacian (fun μ=>(u (j+1) μ)^2) ψ)^2)*
      factorProduct (fun μ=>(u 0 μ)^2)
        (diagonalFlow n α u j (barePropagator (n:=scaleIndex n (j+1)) (fun μ=>(u (j+1) μ)^2)))

/-- The complete determinant of the actual charged Wilson Haar tangent.
Compatible SU(2) Cartan roots and nonzero coarse covariant modes discharge
the diagonal initialization and every intermediate conditional factor. -/
theorem chargedDeterminant_diagonalFlow {α : ℝ} (hα : 0<α) (n j : ℕ)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ)
    (h0 : ∀ψ : AddChar (Site 4 n) ℂ,modeGradient (fun μ=>(b 0 μ:ℂ)^2) ψ≠0) :
    SU2WilsonAveragedSchur.chargedDeterminant n j α (fun k μ=>(b k μ:ℂ))=
      diagonalDeterminant n α (fun k μ=>(b k μ:ℂ)) j := by
  unfold diagonalDeterminant
  rw [chargedDeterminant_eq_symbolProduct hα n j b hb]
  apply symbolProduct_bare_diagonalFlow n hα (fun k μ=>(b k μ:ℂ))
    (fun k μ=>(b k μ).norm_coe) _ h0 j
  intro k μ
  exact congrArg (fun z : Circle=>(z:ℂ)) (hb k μ)



lemma character_step_period (n : ℕ) (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) :
    (ψ (step μ))^(n+3)=1 := by
  have he : (n+3) • (step μ : Site 4 n)=0 := by
    funext ν
    simp only [Pi.smul_apply,step,smul_ite,smul_zero,nsmul_eq_mul]
    split_ifs <;> simp
  rw [←AddChar.map_nsmul_eq_pow,he,AddChar.map_zero_eq_one]

/-- A nontrivial global charged holonomy prevents every coarse covariant
zero mode. The condition is on the winding holonomy, not on individual links. -/
theorem nonzero_modes_of_holonomy {n : ℕ} (ζ : Fin 4 → ℂ)
    (hζ : ∃μ,(ζ μ)^(n+3)≠1) (ψ : AddChar (Site 4 n) ℂ) : modeGradient ζ ψ≠0 := by
  obtain ⟨μ,hμ⟩:=hζ
  intro hz
  have he:=congrFun hz μ
  change ζ μ*ψ (step μ)-1=0 at he
  have hh : ζ μ*ψ (step μ)=1:=sub_eq_zero.mp he
  have hp:=congrArg (fun z : ℂ=>z^(n+3)) hh
  rw [mul_pow,character_step_period n ψ μ,mul_one,one_pow] at hp
  exact hμ hp

/-- The existing side-three calibration has a nontrivial global charged
holonomy, so the all-depth diagonal formula applies without a zero-mode
hypothesis supplied by a numerical computation. -/
lemma calibration_nonzero_modes (ψ : AddChar (Site 4 0) ℂ) :
    modeGradient (fun μ=>(SU2WilsonAveragedCartanJets.circleRoots calibrationAngles 0 μ:ℂ)^2) ψ≠0 := by
  apply nonzero_modes_of_holonomy
  refine ⟨0,?_⟩
  have he : (SU2WilsonAveragedCartanJets.circleRoots calibrationAngles 0 0)^6=Circle.exp Real.pi := by
    simp only [SU2WilsonAveragedCartanJets.circleRoots,pow_zero,div_one,calibrationAngles,ite_true]
    rw [←Circle.exp_natCast_mul]
    congr 1
    ring
  have hc:=congrArg (fun z : Circle=>(z:ℂ)) he
  simp only [Circle.coe_pow,Circle.coe_exp,Complex.exp_pi_mul_I] at hc
  rw [←pow_mul]
  norm_num only [Nat.reduceAdd,Nat.reduceMul] at *
  rw [hc]
  norm_num

/-- Fixed finite volume and depth precede the beta-to-infinity Haar limit.
The identity reference determinant stays explicit: its covariant zero mode
has not been replaced by a formal inverse. -/
theorem tendsto_generatedFreeEnergy_diagonal {α : ℝ} (hα : 0<α) (n j : ℕ)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ)
    (h0 : ∀ψ : AddChar (Site 4 n) ℂ,modeGradient (fun μ=>(b 0 μ:ℂ)^2) ψ≠0) :
    Tendsto (fun t : ℝ=>SU2WilsonAveragedLaplace.generatedFreeEnergy n j ((t^2)⁻¹) α
      (SU2WilsonAveragedCartanJets.circleFamily n b 0)) (𝓝[Ioi (0:ℝ)] 0)
      (𝓝 (Real.log (diagonalDeterminant n α (fun k μ=>(b k μ:ℂ)) j).re-
        Real.log (SU2WilsonAveragedSchur.chargedDeterminant n j α (fun _ _=>1)).re)) := by
  have h:=SU2WilsonAveragedSchur.tendsto_generatedFreeEnergy_schur hα n j b hb
  rw [chargedDeterminant_diagonalFlow hα n j b hb h0] at h
  exact h

lemma momentumChar_zero_eq_one (n : ℕ) : momentumChar n 0=1 := by
  apply DFunLike.ext
  intro x
  exact momentumChar_zero n x

lemma aliasMomentum_zero (n : ℕ) : aliasMomentum n 0 0=0 := by
  funext μ
  simp only [aliasMomentum,Pi.zero_apply,ZMod.val_zero,Fin.val_zero,mul_zero,add_zero,
    Nat.cast_zero]

lemma aliasChar_zero_iff (n : ℕ) (ε : Corner) :
    momentumChar (doubleIndex n) (aliasMomentum n 0 ε)=1 ↔ ε=0 := by
  rw [←momentumChar_zero_eq_one (doubleIndex n)]
  constructor
  · intro h
    apply aliasMomentum_injective n 0
    have h':=momentumChar_injective (doubleIndex n) h
    rw [aliasMomentum_zero]
    exact h'
  · intro h
    subst ε
    rw [aliasMomentum_zero]

lemma modeGradient_one_nonzero {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (hψ : ψ≠1) :
    modeGradient (fun _=>1) ψ≠0 := by
  intro hz
  apply hψ
  apply char_ext_steps
  intro μ
  have h:=congrFun hz μ
  change 1*ψ (step μ)-1=0 at h
  change ψ (step μ)=1
  simpa only [one_mul] using sub_eq_zero.mp h

lemma restrictChar_one (n : ℕ) : restrictChar (1 : AddChar (Site 4 (doubleIndex n)) ℂ)=1 := by
  apply DFunLike.ext
  intro x
  rfl

lemma aliasChar_ne_one {n : ℕ} (p : Site 4 n) (hp : momentumChar n p≠1) (ε : Corner) :
    momentumChar (doubleIndex n) (aliasMomentum n p ε)≠1 := by
  intro h
  have hr:=congrArg restrictChar h
  rw [aliasMomentum_restrict,restrictChar_one] at hr
  exact hp hr

/-- The trivial physical symbol is zero. Its auxiliary positive diagonal
value is never used as an inverse massless propagator. -/
def referencePrecisionFamily {n : ℕ}
    (D : AddChar (Site 4 n) ℂ → Fin 4 → ℂ) (ψ : AddChar (Site 4 n) ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ:=if ψ=1 then 0 else precisionFamily (fun _=>1) D ψ

def referenceFactor {n : ℕ} (D : AddChar (Site 4 n) ℂ → Fin 4 → ℂ)
    (ψ : AddChar (Site 4 n) ℂ) : ℂ:=
  if ψ=1 then 1 else modeDetFactor (modeGradient (fun _=>1) ψ) (D ψ)

def referenceFactorProduct {n : ℕ} (D : AddChar (Site 4 n) ℂ → Fin 4 → ℂ) : ℂ:=
  ∏ψ : AddChar (Site 4 n) ℂ,referenceFactor D ψ

lemma referencePrecisionFamily_zero_alias (n : ℕ)
    (D : AddChar (Site 4 (doubleIndex n)) ℂ → Fin 4 → ℂ) (ε : Corner) :
    referencePrecisionFamily D (momentumChar (doubleIndex n) (aliasMomentum n 0 ε))=
      if ε=0 then 0 else modePrecision
        (modeGradient (fun _=>1) (momentumChar (doubleIndex n) (aliasMomentum n 0 ε)))
        (fun μ=>(D (momentumChar (doubleIndex n) (aliasMomentum n 0 ε)) μ)⁻¹) := by
  simp only [referencePrecisionFamily,aliasChar_zero_iff,precisionFamily]

lemma aliasMatrix_congr_alias (n : ℕ) (p : Site 4 n)
    (K K' : AddChar (Site 4 (doubleIndex n)) ℂ → Matrix (Fin 4) (Fin 4) ℂ)
    (hK : ∀ε : Corner,K (momentumChar (doubleIndex n) (aliasMomentum n p ε))=
      K' (momentumChar (doubleIndex n) (aliasMomentum n p ε))) :
    aliasMatrix (momentumChar n p) K=aliasMatrix (momentumChar n p) K' := by
  ext e f
  rw [aliasMatrix_momentum,aliasMatrix_momentum]
  simp_rw [hK]

lemma reference_cellConditional_eq {n : ℕ} (p : Site 4 n) (hp : momentumChar n p≠1)
    (α : ℝ) (D : AddChar (Site 4 (doubleIndex n)) ℂ → Fin 4 → ℂ) :
    cellConditional (momentumChar n p) α (fun _=>1) (referencePrecisionFamily D)=
      cellConditional (momentumChar n p) α (fun _=>1) (precisionFamily (fun _=>1) D) := by
  unfold cellConditional
  refine congrArg₂ (fun x y : Matrix FreeCell FreeCell ℂ => x + y) ?_ rfl
  apply aliasMatrix_congr_alias
  intro ε
  rw [referencePrecisionFamily,ite_eq_right (aliasChar_ne_one p hp ε)]

lemma generated_referencePrecisionFamily {n : ℕ} {α : ℝ} (hα : 0<α)
    (D : AddChar (Site 4 (doubleIndex n)) ℂ → Fin 4 → ℂ) (hD : ∀χ μ,0<D χ μ) :
    generatedSymbol α (fun _=>1) (referencePrecisionFamily D)=
      referencePrecisionFamily (propagatorStep α (fun _=>1) D) := by
  funext ψ
  obtain ⟨p,hp⟩:=(momentumEquiv n).surjective ψ
  change momentumChar n p=ψ at hp
  subst ψ
  by_cases hψ : momentumChar n p=1
  · have hp0 : p=0:=momentumChar_injective n (hψ.trans (momentumChar_zero_eq_one n).symm)
    subst p
    rw [referencePrecisionFamily,ite_eq_left (momentumChar_zero_eq_one n)]
    exact zero_generated_symbol n hα
      (fun e=> (D (momentumChar (doubleIndex n) (aliasMomentum n 0 e.1)) e.2)⁻¹)
      (fun e=>inv_pos.mpr (hD _ _)) _ (referencePrecisionFamily_zero_alias n D)
  · rw [referencePrecisionFamily,ite_eq_right hψ]
    have he : generatedSymbol α (fun _=>1) (referencePrecisionFamily D) (momentumChar n p)=
        generatedSymbol α (fun _=>1) (precisionFamily (fun _=>1) D) (momentumChar n p) := by
      unfold generatedSymbol
      rw [reference_cellConditional_eq p hψ]
    rw [he,generated_precisionFamily hα (fun _=>1) (fun _=>norm_one) D hD _]
    · simp only [one_pow]
    · simpa only [coarseGradient_eq_mode,one_pow] using modeGradient_one_nonzero _ hψ


lemma prod_referenceFactor_zero_alias (n : ℕ)
    (D : AddChar (Site 4 (doubleIndex n)) ℂ → Fin 4 → ℂ) :
    (∏ε : Corner,referenceFactor D (momentumChar (doubleIndex n) (aliasMomentum n 0 ε)))=
      ∏ε : NonzeroCorner,modeDetFactor
        (modeGradient (fun _=>1) (momentumChar (doubleIndex n) (aliasMomentum n 0 ε.val)))
        (D (momentumChar (doubleIndex n) (aliasMomentum n 0 ε.val))) := by
  rw [prod_corner_split]
  simp only [referenceFactor,aliasChar_zero_iff,ite_true,one_mul]
  apply prod_congr rfl
  intro ε _
  rw [ite_eq_right ε.property]

def harmonicDivisor {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) : ℂ:=
  if ψ=1 then 1/16 else 1

lemma prod_harmonicDivisor (n : ℕ) :
    (∏ψ : AddChar (Site 4 n) ℂ,harmonicDivisor ψ)=(1/16:ℂ) := by
  rw [prod_eq_single (1 : AddChar (Site 4 n) ℂ)]
  · simp only [harmonicDivisor,ite_true]
  · intro ψ _ hψ
    exact ite_eq_right hψ
  · intro hn
    exact False.elim (hn (mem_univ _))

lemma reference_conditional_det_factor (n : ℕ) (p : Site 4 n) {α : ℝ} (hα : 0<α)
    (D : AddChar (Site 4 (doubleIndex n)) ℂ → Fin 4 → ℂ) (hD : ∀χ μ,0<D χ μ) :
    (cellConditional (momentumChar n p) α (fun _=>1) (referencePrecisionFamily D)).det*
      (∏ε : Corner,referenceFactor D (momentumChar (doubleIndex n) (aliasMomentum n p ε)))=
      (α:ℂ)^4*harmonicDivisor (momentumChar n p)*
        referenceFactor (propagatorStep α (fun _=>1) D) (momentumChar n p) := by
  by_cases hψ : momentumChar n p=1
  · have hp0 : p=0:=momentumChar_injective n (hψ.trans (momentumChar_zero_eq_one n).symm)
    subst p
    rw [prod_referenceFactor_zero_alias]
    have h:=zero_conditional_det_factor n hα
      (fun e=>D (momentumChar (doubleIndex n) (aliasMomentum n 0 e.1)) e.2)
      (fun e=>hD _ _) (referencePrecisionFamily D) (referencePrecisionFamily_zero_alias n D)
    simpa only [harmonicDivisor,referenceFactor,momentumChar_zero_eq_one,ite_true,mul_one,one_mul,
      div_eq_mul_inv] using h
  · rw [reference_cellConditional_eq p hψ]
    have hf : (∏ε : Corner,referenceFactor D (momentumChar (doubleIndex n) (aliasMomentum n p ε)))=
        ∏ε : Corner,modeDetFactor
          (modeGradient (fun _=>1) (momentumChar (doubleIndex n) (aliasMomentum n p ε)))
          (D (momentumChar (doubleIndex n) (aliasMomentum n p ε))) := by
      apply prod_congr rfl
      intro ε _
      exact ite_eq_right (aliasChar_ne_one p hψ ε)
    rw [hf]
    have hd : coarseGradient (momentumChar n p) (fun _=>1)≠0 := by
      simpa only [coarseGradient_eq_mode,one_pow] using modeGradient_one_nonzero _ hψ
    have h:=conditional_det_factor n p hα (fun _=>1) (fun _=>norm_one) D hD hd
    simpa only [harmonicDivisor,referenceFactor,hψ,ite_false,mul_one,one_pow] using h

/-- Complete one-step identity reference factor. The unique zero coarse
character contributes one sixteenth while every nonzero fiber telescopes. -/
theorem reference_step_determinant_product {n : ℕ} {α : ℝ} (hα : 0<α)
    (D : AddChar (Site 4 (doubleIndex n)) ℂ → Fin 4 → ℂ) (hD : ∀χ μ,0<D χ μ) :
    (∏ψ : AddChar (Site 4 n) ℂ,
      (cellConditional ψ α (fun _=>1) (referencePrecisionFamily D)).det)*
        referenceFactorProduct D=
      (α:ℂ)^(4*Fintype.card (AddChar (Site 4 n) ℂ))*(1/16:ℂ)*
        referenceFactorProduct (propagatorStep α (fun _=>1) D) := by
  have hcell (ψ : AddChar (Site 4 n) ℂ) :
      (cellConditional ψ α (fun _=>1) (referencePrecisionFamily D)).det*
        (∏χ : CharFiber n ψ,referenceFactor D χ.val)=
      (α:ℂ)^4*harmonicDivisor ψ*referenceFactor (propagatorStep α (fun _=>1) D) ψ := by
    obtain ⟨p,hp⟩:=(momentumEquiv n).surjective ψ
    change momentumChar n p=ψ at hp
    subst ψ
    have he:=Equiv.prod_comp (aliasEquiv n p)
      (fun χ : CharFiber n (momentumChar n p)=>referenceFactor D χ.val)
    rw [←he]
    exact reference_conditional_det_factor n p hα D hD
  have hFine : (∏ψ : AddChar (Site 4 n) ℂ,∏χ : CharFiber n ψ,referenceFactor D χ.val)=
      referenceFactorProduct D:=Fintype.prod_fiberwise restrictChar (referenceFactor D)
  have h : (∏ψ : AddChar (Site 4 n) ℂ,
      (cellConditional ψ α (fun _=>1) (referencePrecisionFamily D)).det*
        (∏χ : CharFiber n ψ,referenceFactor D χ.val))=
      ∏ψ : AddChar (Site 4 n) ℂ,
        (α:ℂ)^4*harmonicDivisor ψ*referenceFactor (propagatorStep α (fun _=>1) D) ψ := by
    apply prod_congr rfl
    intro ψ _
    exact hcell ψ
  simp only [prod_mul_distrib,prod_const,card_univ,←pow_mul] at h
  rw [hFine,prod_harmonicDivisor] at h
  exact h


/-- The reference telescope retains one harmonic factor for each actual
elimination step, in addition to all four alpha powers per cell. -/
theorem symbolProduct_referenceFlow (n : ℕ) {α : ℝ} (hα : 0<α) :
    ∀j (D : AddChar (Site 4 (scaleIndex n (j+1))) ℂ → Fin 4 → ℂ), (∀χ μ,0<D χ μ) →
      symbolProduct n α (fun _ _=>1) j (referencePrecisionFamily D)*referenceFactorProduct D=
        (α:ℂ)^(4*historyCellCount n j)*(1/16:ℂ)^(j+1)*
          referenceFactorProduct (diagonalFlow n α (fun _ _=>1) j D) := by
  intro j
  induction j with
  | zero=>
    intro D hD
    have h:=reference_step_determinant_product (n:=n) hα D hD
    simpa only [symbolProduct,one_pow,diagonalFlow,historyCellCount,Nat.zero_add,pow_one] using h
  | succ j ih=>
    intro D hD
    let Dnext:=propagatorStep α (fun _=>1) D
    have hDnext : ∀χ μ,0<Dnext χ μ:=propagatorStep_pos hα _ D hD
    have hGen:=generated_referencePrecisionFamily hα D hD
    let P:=∏ψ : AddChar (Site 4 (scaleIndex n (j+1))) ℂ,
      (cellConditional ψ α (fun _=>1) (referencePrecisionFamily D)).det
    have hstep : P*referenceFactorProduct D=
        (α:ℂ)^(4*Fintype.card (AddChar (Site 4 (scaleIndex n (j+1))) ℂ))*(1/16:ℂ)*
          referenceFactorProduct Dnext:=reference_step_determinant_product hα D hD
    have ht:=ih Dnext hDnext
    simp only [symbolProduct,diagonalFlow,one_pow]
    rw [hGen]
    change (P*symbolProduct n α (fun _ _=>1) j (referencePrecisionFamily Dnext))*
        referenceFactorProduct D=
      (α:ℂ)^(4*historyCellCount n (j+1))*(1/16:ℂ)^(j+1+1)*
        referenceFactorProduct (diagonalFlow n α (fun _ _=>1) j Dnext)
    calc
      _=symbolProduct n α (fun _ _=>1) j (referencePrecisionFamily Dnext)*
          (P*referenceFactorProduct D):=by ring
      _=symbolProduct n α (fun _ _=>1) j (referencePrecisionFamily Dnext)*
          ((α:ℂ)^(4*Fintype.card (AddChar (Site 4 (scaleIndex n (j+1))) ℂ))*(1/16:ℂ)*
            referenceFactorProduct Dnext):=by rw [hstep]
      _=((α:ℂ)^(4*Fintype.card (AddChar (Site 4 (scaleIndex n (j+1))) ℂ))*(1/16:ℂ))*
          (symbolProduct n α (fun _ _=>1) j (referencePrecisionFamily Dnext)*
            referenceFactorProduct Dnext):=by ring
      _=((α:ℂ)^(4*Fintype.card (AddChar (Site 4 (scaleIndex n (j+1))) ℂ))*(1/16:ℂ))*
          ((α:ℂ)^(4*historyCellCount n j)*(1/16:ℂ)^(j+1)*
            referenceFactorProduct (diagonalFlow n α (fun _ _=>1) j Dnext)):=by rw [ht]
      _=_:=by rw [historyCellCount,Nat.mul_add,pow_add,pow_succ];ring

/-- The value one at the trivial character is an unused positive auxiliary
coordinate. Nontrivial characters use the actual Maxwell inverse. -/
def referenceBarePropagator {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (_ : Fin 4) : ℂ:=
  if ψ=1 then 1 else (modeLaplacian (fun _=>1) ψ)⁻¹

lemma referenceBarePropagator_pos {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) :
    0<referenceBarePropagator ψ μ := by
  unfold referenceBarePropagator
  by_cases hψ : ψ=1
  · rw [ite_eq_left hψ]
    exact zero_lt_one
  · rw [ite_eq_right hψ]
    exact inv_pos.mpr (modeLaplacian_pos _ ψ (modeGradient_one_nonzero ψ hψ))

lemma maxwellSymbol_one_zero (n : ℕ) : maxwellSymbol (fun _=>1) (1 : AddChar (Site 4 n) ℂ)=0 := by
  rw [maxwellSymbol_hodge]
  have hd : modeGradient (fun _=>1) (1 : AddChar (Site 4 n) ℂ)=0 := by
    funext μ
    simp [modeGradient]
  ext μ ν
  simp [modeLaplacian,hd,Matrix.vecMulVec,Matrix.of_apply]

lemma referencePrecisionFamily_bare {n : ℕ} :
    referencePrecisionFamily (referenceBarePropagator (n:=n))=maxwellSymbol (fun _=>1) := by
  funext ψ
  by_cases hψ : ψ=1
  · subst ψ
    rw [referencePrecisionFamily,ite_eq_left rfl,maxwellSymbol_one_zero]
  · simp only [referencePrecisionFamily,referenceBarePropagator,precisionFamily,hψ,ite_false,inv_inv]
    exact modePrecision_maxwell _ ψ (modeGradient_one_nonzero ψ hψ)

def referenceLaplacianProduct (n : ℕ) : ℂ:=
  ∏ψ : AddChar (Site 4 n) ℂ,if ψ=1 then 1 else (modeLaplacian (fun _=>1) ψ)^2

lemma referenceFactorProduct_bare_cancel (n : ℕ) :
    referenceFactorProduct (referenceBarePropagator (n:=n))*referenceLaplacianProduct n=1 := by
  unfold referenceFactorProduct referenceLaplacianProduct
  rw [←prod_mul_distrib]
  apply prod_eq_one
  intro ψ _
  by_cases hψ : ψ=1
  · simp only [referenceFactor,hψ,ite_true,mul_one]
  · simp only [referenceFactor,hψ,ite_false]
    have he : referenceBarePropagator ψ=fun _ : Fin 4=>(modeLaplacian (fun _=>1) ψ)⁻¹:=by
      funext μ
      exact ite_eq_right hψ
    rw [he,modeDetFactor_bare _ ψ (modeGradient_one_nonzero ψ hψ)]
    exact inv_mul_cancel₀ (pow_ne_zero _ (ne_of_gt
      (modeLaplacian_pos _ ψ (modeGradient_one_nonzero ψ hψ))))

def referenceDiagonalDeterminant (n : ℕ) (α : ℝ) (j : ℕ) : ℂ:=
  (α:ℂ)^(4*historyCellCount n j)*(1/16:ℂ)^(j+1)*referenceLaplacianProduct (scaleIndex n (j+1))*
    referenceFactorProduct (diagonalFlow n α (fun _ _=>1) j
      (referenceBarePropagator (n:=scaleIndex n (j+1))))

theorem symbolProduct_referenceBare (n : ℕ) {α : ℝ} (hα : 0<α) (j : ℕ) :
    symbolProduct n α (fun _ _=>1) j (maxwellSymbol (fun _=>1))=
      referenceDiagonalDeterminant n α j := by
  have h:=symbolProduct_referenceFlow n hα j (referenceBarePropagator (n:=scaleIndex n (j+1)))
    referenceBarePropagator_pos
  have hc:=referenceFactorProduct_bare_cancel (scaleIndex n (j+1))
  rw [referencePrecisionFamily_bare] at h
  calc
    _=symbolProduct n α (fun _ _=>1) j (maxwellSymbol (fun _=>1))*
        (referenceFactorProduct (referenceBarePropagator (n:=scaleIndex n (j+1)))*
          referenceLaplacianProduct (scaleIndex n (j+1))):=by rw [hc,mul_one]
    _=(symbolProduct n α (fun _ _=>1) j (maxwellSymbol (fun _=>1))*
        referenceFactorProduct (referenceBarePropagator (n:=scaleIndex n (j+1))))*
          referenceLaplacianProduct (scaleIndex n (j+1)):=by ring
    _=((α:ℂ)^(4*historyCellCount n j)*(1/16:ℂ)^(j+1)*
        referenceFactorProduct (diagonalFlow n α (fun _ _=>1) j
          (referenceBarePropagator (n:=scaleIndex n (j+1)))))*
            referenceLaplacianProduct (scaleIndex n (j+1)):=by rw [h]
    _=_:=by unfold referenceDiagonalDeterminant;ring

/-- Actual complete identity reference determinant, with its harmonic factor
and all finite-depth normalizations. -/
theorem chargedDeterminant_referenceDiagonal {α : ℝ} (hα : 0<α) (n j : ℕ) :
    SU2WilsonAveragedSchur.chargedDeterminant n j α (fun _ _=>1)=
      referenceDiagonalDeterminant n α j := by
  have h:=chargedDeterminant_eq_symbolProduct hα n j (fun _ _=>(1:Circle)) (by simp)
  simp only [Circle.coe_one,one_pow] at h
  rw [h]
  exact symbolProduct_referenceBare n hα j

/-- Fixed-volume Haar limit with both the nonzero charged background and the
identity reference expressed by the complete finite diagonal recursions. -/
theorem tendsto_generatedFreeEnergy_diagonal_reference {α : ℝ} (hα : 0<α) (n j : ℕ)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ)
    (h0 : ∀ψ : AddChar (Site 4 n) ℂ,modeGradient (fun μ=>(b 0 μ:ℂ)^2) ψ≠0) :
    Tendsto (fun t : ℝ=>SU2WilsonAveragedLaplace.generatedFreeEnergy n j ((t^2)⁻¹) α
      (SU2WilsonAveragedCartanJets.circleFamily n b 0)) (𝓝[Ioi (0:ℝ)] 0)
      (𝓝 (Real.log (diagonalDeterminant n α (fun k μ=>(b k μ:ℂ)) j).re-
        Real.log (referenceDiagonalDeterminant n α j).re)) := by
  have h:=tendsto_generatedFreeEnergy_diagonal hα n j b hb h0
  rw [chargedDeterminant_referenceDiagonal hα n j] at h
  exact h


lemma referenceDiagonalDeterminant_pos {α : ℝ} (hα : 0<α) (n j : ℕ) :
    0<referenceDiagonalDeterminant n α j := by
  have he:=SU2WilsonAveragedSchur.det_gramMatrix hα n j
    (fun _ _=>(1:Circle)) (by simp)
  have hp:=SU2WilsonAveragedGaussian.gramMatrix_det_pos hα n j
    (fun _ _=>(1:Circle)) (by simp)
  simp only [Circle.coe_one] at he hp
  rw [he,chargedDeterminant_referenceDiagonal hα n j] at hp
  exact hp

/-- A strict reversal in the complete closed finite determinants would
refute eventual nonnegativity of the actual normalized Haar free energy.
The numerical inequality remains an explicit premise. -/
theorem frequently_negative_of_diagonal_lt {α : ℝ} (hα : 0<α) (n j : ℕ)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ)
    (h0 : ∀ψ : AddChar (Site 4 n) ℂ,modeGradient (fun μ=>(b 0 μ:ℂ)^2) ψ≠0)
    (hd : (diagonalDeterminant n α (fun k μ=>(b k μ:ℂ)) j).re<
      (referenceDiagonalDeterminant n α j).re) :
    ∃ᶠβ : ℝ in atTop,SU2WilsonAveragedLaplace.generatedFreeEnergy n j β α
      (SU2WilsonAveragedCartanJets.circleFamily n b 0)<0 := by
  apply SU2WilsonAveragedSchur.frequently_negative_of_chargedDeterminant_lt hα n j b hb
  rw [chargedDeterminant_diagonalFlow hα n j b hb h0,chargedDeterminant_referenceDiagonal hα n j]
  exact hd

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedPropagatorChain
