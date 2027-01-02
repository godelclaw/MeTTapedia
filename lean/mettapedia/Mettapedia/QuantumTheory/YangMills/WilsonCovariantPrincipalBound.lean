/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonKineticBounds
import Mettapedia.QuantumTheory.YangMills.WilsonCovariantFourierProduct

/-!
# Operator bounds from a complementary Wilson Fourier factor

The actual precision-four Gaussian curvature coefficient c is below 611.
Its complementary factor sqrt(1024-c) has holomorphic germs on the existing
factor radius and the same finite-torus exponential kernel envelope.
The true nonnegative counting Grams of the original two real factor rows
and their complement have constant principal sum 1024-lambda.

Write delta = theta*curvatureBudget + windingBudget*exp(-eta_g*(n+3)/8).
On fields with all plaquette chords at most theta, the combined error is
at most 2*delta in every spatial norm from zero to responseRate/4,
including the frozen rate. Positivity gives counting-L2 operator bounds
1024+2*delta for the actual reference Gram and
1024+lambda+3*delta for the covariantized principal coefficient. Explicit
coupling and side thresholds replace delta by any positive epsilon.
Constants precede volume, reference index, background and input field.
No simultaneous diagonalization of curved transports is assumed.

These are operator bounds for the constructed nonlinear kinetic reference.
The covariantized identity-phase coefficient is not identified here with
the full charged flat multiplier or an actual generated Hamiltonian.
Current kinetic/winding and remainder comparison, normalized-kernel and
Haar contacts, the fixed-rate current inverse and unrestricted bad-region
source and variance payments remain separate obligations.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Finset Metric
open scoped Classical ComplexOrder Matrix Quaternion ContDiff
namespace Mettapedia.QuantumTheory.YangMills.WilsonCovariantPrincipalBound
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonCoordinates SU2WilsonBlockPilot
open WilsonKineticReference WilsonKineticCurvature WilsonKineticBounds
open SU2WilsonAveragedGaussianAnalytic SU2WilsonAveragedGaussianPrecision
open Mettapedia.Analysis

def complementFactor (j : ℕ) (p : Fin 4 → ℝ) (μ ν : Fin 4) : ℂ :=
  Complex.sqrt ((1024:ℂ)-momentumCoefficient j p μ ν)

lemma complementFactor_norm_sq (j : ℕ) (p : Fin 4 → ℝ) (μ ν : Fin 4) :
    ‖complementFactor j p μ ν‖^2+
      coefficient 0 (momentumRoots p) j 1 μ ν=1024 := by
  have hc := coefficient_upper 0 (momentumRoots p) (momentumRoots_unit p)
    (momentumRoots_compatible p) j 1 μ ν
  have hp : 0≤1024-coefficient 0 (momentumRoots p) j 1 μ ν := by linarith
  have he : complementFactor j p μ ν=
      (Real.sqrt (1024-coefficient 0 (momentumRoots p) j 1 μ ν):ℂ) := by
    unfold complementFactor momentumCoefficient
    rw [←Complex.ofReal_ofNat 1024,←Complex.ofReal_sub]
    exact Complex.sqrt_of_nonneg (Complex.real_le_real.mpr hp)
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt hp]
  ring

lemma complementRadius_le : factorRadius≤
    PositiveFourierFactor.radius precisionRadius (1107296256+1025) 1 := by
  unfold factorRadius PositiveFourierFactor.radius HolomorphicDiskBounds.nonzeroRadius
  apply min_le_min le_rfl
  rw [div_le_div_iff₀ (by norm_num : (0:ℝ)<8*1107296256)
    (by norm_num : (0:ℝ)<8*(1107296256+1025))]
  norm_num [wilsonReserve]
  nlinarith [precisionRadius_pos]

theorem complementFactor_germs (j : ℕ) (p : Fin 4 → ℝ) (ι μ ν : Fin 4) (x : ℝ) :
    ∃ F : ℂ → ℂ,DifferentiableOn ℂ F (ball 0 factorRadius) ∧
      (∀ z : ℂ,‖z‖≤factorRadius → ‖F z‖≤40000) ∧
      (∀ t : ℝ,|t|≤factorRadius → complementFactor j (Function.update p ι (x+t)) μ ν=F (t:ℂ)) := by
  obtain ⟨F,hF,hbound,hmatch⟩ := momentumCoefficient_germs j p ι μ ν x
  let G : ℂ → ℂ := fun z=>(1025:ℂ)-F z
  have hG : DifferentiableOn ℂ G (ball 0 precisionRadius) := hF.const_sub _
  have hGb (z : ℂ) (hz : ‖z‖≤precisionRadius) : ‖G z‖≤1107296256+1025 := by
    exact (norm_sub_le _ _).trans (by norm_num;linarith [hbound z hz])
  have hzero : (2:ℝ)≤(G 0).re := by
    have hm := hmatch 0 (by simpa only [abs_zero] using precisionRadius_pos.le)
    simp only [add_zero,Complex.ofReal_zero] at hm
    have hc := coefficient_upper 0 (momentumRoots (Function.update p ι x))
      (momentumRoots_unit _) (momentumRoots_compatible _) j 1 μ ν
    dsimp only [G]
    rw [←hm,momentumCoefficient,Complex.sub_re,Complex.ofReal_re]
    norm_num
    linarith
  refine ⟨fun z=>Complex.sqrt ((1024:ℂ)-F z),?_,?_,?_⟩
  · have hd := PositiveFourierFactor.differentiableOn_factor G precisionRadius_pos
      (by norm_num : (0:ℝ)<1107296256+1025) (by norm_num : (0:ℝ)<1) hG hGb (by simpa only [mul_one] using hzero)
    have he : (fun z=>Complex.sqrt ((1024:ℂ)-F z))=(fun z=>Complex.sqrt (G z-(1:ℂ))) := by
      funext z;congr 1;dsimp only [G];ring
    rw [he]
    exact hd.mono (ball_subset_ball complementRadius_le)
  · intro z hz
    have h := PositiveFourierFactor.factor_norm_le G precisionRadius_pos (by norm_num : (0:ℝ)≤1) hGb
      (hz.trans complementRadius_le)
    have he : G z-(1:ℂ)=(1024:ℂ)-F z := by dsimp only [G];ring
    norm_num only [Complex.ofReal_one] at h
    rw [he] at h
    refine h.trans ?_
    apply (Real.sqrt_le_iff).mpr
    norm_num
  · intro t ht
    unfold complementFactor
    rw [hmatch t (ht.trans factorRadius_le_precision)]


open SU2WilsonAveragedFourier SU2WilsonAveragedAlias
open Mettapedia.Analysis.FiniteFourierLocalization

def complementSymbol (n j : ℕ) (ψ : AddChar (Site 4 n) ℂ) (μ ν : Fin 4) : ℂ :=
  Complex.sqrt ((1024:ℂ)-(coefficient n (fun _ _=>1) j ψ μ ν:ℂ))

lemma complementSymbol_momentum (n j : ℕ) (p : Site 4 n) (μ ν : Fin 4) :
    complementSymbol n j (momentumChar n p) μ ν=
      complementFactor j (fun κ=>mesh (2*Real.pi) (n+3)*(p κ).val) μ ν := by
  unfold complementSymbol complementFactor
  rw [coefficient_eq_momentumCoefficient n j (fun _ _=>1) (by intros;simp) (by intros;simp)
    (momentumChar n p) (fun κ=>mesh (2*Real.pi) (n+3)*(p κ).val)]
  intro κ
  simp only [one_pow,one_mul,momentumChar_step_exp,Circle.coe_exp]
  congr 1
  unfold mesh
  push_cast
  ring

lemma complementSymbol_norm_sq (n j : ℕ) (ψ : AddChar (Site 4 n) ℂ) (μ ν : Fin 4) :
    ‖complementSymbol n j ψ μ ν‖^2+coefficient n (fun _ _=>1) j ψ μ ν=1024 := by
  have hc := coefficient_upper n (fun _ _=>1) (by intros;simp) (by intros;simp) j ψ μ ν
  have hp : 0≤1024-coefficient n (fun _ _=>1) j ψ μ ν := by linarith
  have he : complementSymbol n j ψ μ ν=(Real.sqrt (1024-coefficient n (fun _ _=>1) j ψ μ ν):ℂ) := by
    unfold complementSymbol
    rw [←Complex.ofReal_ofNat 1024,←Complex.ofReal_sub]
    exact Complex.sqrt_of_nonneg (Complex.real_le_real.mpr hp)
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt hp]
  ring

theorem contDiff_complementFactor_coordinate (j : ℕ) (p : Fin 4 → ℝ) (ι μ ν : Fin 4) :
    ContDiff ℝ ∞ (fun x : ℝ=>complementFactor j (Function.update p ι x) μ ν) := by
  apply HolomorphicDiskBounds.contDiff_of_germs _ factorRadius_pos
  intro x
  obtain ⟨F,hF,_,hmatch⟩ := complementFactor_germs j p ι μ ν x
  exact ⟨F,hF,hmatch⟩

theorem complementFactor_iteratedDeriv_bound (j : ℕ) (p : Fin 4 → ℝ)
    (ι μ ν : Fin 4) (k : ℕ) (x : ℝ) :
    ‖iteratedDeriv k (fun y : ℝ=>complementFactor j (Function.update p ι y) μ ν) x‖≤
      (k.factorial:ℝ)*40000/(factorRadius/2)^k :=
  HolomorphicDiskBounds.real_iteratedDeriv_bound _ factorRadius_pos
    (complementFactor_germs j p ι μ ν) k x

theorem complementFactor_coordinate_periodic (j : ℕ) (p : Fin 4 → ℝ) (ι μ ν : Fin 4) :
    Function.Periodic (fun x : ℝ=>complementFactor j (Function.update p ι x) μ ν) (2*Real.pi) := by
  intro x
  exact congrArg (fun z : ℂ=>Complex.sqrt ((1024:ℂ)-z))
    (momentumCoefficient_coordinate_periodic j p ι μ ν x)

def complementKernel (n j : ℕ) (μ ν : Fin 4) (x y : Site 4 n) : ℂ :=
  multiCoefficient (2*Real.pi) (n+3) 3 (fun ι=>y ι-x ι)
    (fun p=>complementFactor j p μ ν) 0

lemma complementKernel_siteKernel (n j : ℕ) (μ ν : Fin 4) (x y : Site 4 n) :
    complementKernel n j μ ν x y=WilsonCovariantFourierProduct.siteKernel n
      (fun ψ=>complementSymbol n j ψ μ ν) x y := by
  have hc : Fintype.card (Site 4 n)=(n+3)^4 := by simp [Site]
  unfold complementKernel multiCoefficient WilsonCovariantFourierProduct.siteKernel
  rw [hc,Nat.cast_pow]
  have hs := Equiv.sum_comp (momentumEquiv n)
    (fun χ : AddChar (Site 4 n) ℂ=>χ x*star (χ y)*complementSymbol n j χ μ ν)
  rw [←hs]
  refine congrArg₂ (fun x y : ℂ => x * y) rfl ?_
  apply sum_congr rfl
  intro p _
  change _=momentumChar n p x*star (momentumChar n p y)*complementSymbol n j (momentumChar n p) μ ν
  rw [momentumChar_pair,complementSymbol_momentum]
  simp only [Pi.zero_apply,zero_add]

theorem complementKernel_coordinate_decay (n j : ℕ) (μ ν ι : Fin 4) (x y : Site 4 n) :
    ‖complementKernel n j μ ν x y‖≤80000*Real.exp
      (-factorDecayRate*((y ι-x ι).valMinAbs.natAbs:ℝ)) := by
  unfold complementKernel factorDecayRate
  rw [show (80000:ℝ)=2*40000 by norm_num]
  apply multiCoefficient_zmod_exp_decay (n+3) 3 (fun κ=>y κ-x κ) _ 0 ι factorRadius_pos
  · intro b
    simpa only [Fin.update_insertNth] using
      contDiff_complementFactor_coordinate j (ι.insertNth 0 b) ι μ ν
  · intro b
    simpa only [Fin.update_insertNth] using
      complementFactor_coordinate_periodic j (ι.insertNth 0 b) ι μ ν
  · intro b k t
    simpa only [Fin.update_insertNth] using
      complementFactor_iteratedDeriv_bound j (ι.insertNth 0 b) ι μ ν k t

theorem complementKernel_exp_decay (n j : ℕ) (μ ν : Fin 4) (x y : Site 4 n) :
    ‖complementKernel n j μ ν x y‖≤80000*Real.exp
      (-factorDecayRate*dist (x,(0:Fin 4)) (y,(0:Fin 4))) := by
  obtain ⟨ι,_,hι⟩ := Finset.exists_mem_eq_sup (univ : Finset (Fin 4)) univ_nonempty
    (fun κ=>nndist (position (x,(0:Fin 4)) κ) (position (y,(0:Fin 4)) κ))
  have hd : dist (x,(0:Fin 4)) (y,(0:Fin 4))=((y ι-x ι).valMinAbs.natAbs:ℝ) := by
    rw [dist_link_eq,dist_pi_def,hι]
    exact coordinate_distance n x y ι
  rw [hd]
  exact complementKernel_coordinate_decay n j μ ν ι x y


open WilsonCovariantFourierProduct WilsonCovariantCommutator WilsonCovariantEnergy
open WilsonKineticResponse

def complementGram {n : ℕ} (j : ℕ) (U : Link 4 n → SU2) (μ ν : Fin 4)
    (f : WilsonCovariantEnergy.Field n) : WilsonCovariantEnergy.Field n :=
  kernelGram (fun z=>complementKernel n j μ ν 0 z) U f

lemma complement_autocorrelation (n j : ℕ) (μ ν : Fin 4) (r : Site 4 n) :
    kernelAutocorrelation (fun z=>complementKernel n j μ ν 0 z) r=
      (if r=0 then (1024:ℝ) else 0)-(precisionKernel n j μ ν 0 r).re := by
  simp_rw [complementKernel_siteKernel,kernelAutocorrelation_siteKernel]
  have hc : (fun ψ : AddChar (Site 4 n) ℂ=>((‖complementSymbol n j ψ μ ν‖^2:ℝ):ℂ))=
      (fun _=>(1024:ℂ))-(fun ψ=>(coefficient n (fun _ _=>1) j ψ μ ν:ℂ)) := by
    funext ψ
    change ((‖complementSymbol n j ψ μ ν‖^2:ℝ):ℂ)=
      (1024:ℂ)-(coefficient n (fun _ _=>1) j ψ μ ν:ℂ)
    rw [←Complex.ofReal_ofNat 1024,←Complex.ofReal_sub]
    congr 1
    linarith only [complementSymbol_norm_sq n j ψ μ ν]
  rw [hc,siteKernel_sub,siteKernel_const,←precisionKernel_siteKernel]
  simp only [Complex.sub_re]
  by_cases h : r=0
  · norm_num [h]
  · simp only [h,Ne.symm h,ite_false,Complex.zero_re]

lemma complement_wrapped (n j : ℕ) (U : Link 4 n → SU2) (μ ν : Fin 4)
    (f : WilsonCovariantEnergy.Field n) :
    kernelWrapped (fun z=>complementKernel n j μ ν 0 z) U f+principalFilter j U μ ν f=(1024:ℝ) • f := by
  rw [kernelWrapped_autocorrelation]
  simp_rw [complement_autocorrelation,sub_smul,sum_sub_distrib,ite_smul,zero_smul]
  rw [sum_ite_eq',ite_eq_left (mem_univ (0:Site 4 n))]
  have hz : connectorWord (0:Site 4 n) 0=[] := by simp [connectorWord,axisWord]
  simp only [hz,word]
  change (1024:ℝ) • f-principalFilter j U μ ν f+principalFilter j U μ ν f=_
  abel

/-- Both nonnegative Grams have a constant principal sum; their defects
 keep the true ordered curved and winding transports. -/
theorem referenceGram_complement_decomposition {n : ℕ} (j : ℕ)
    (U : Link 4 n → SU2) (μ ν : Fin 4) (f : WilsonCovariantEnergy.Field n) :
    wilsonReserve • f+referenceGram j U μ ν f+complementGram j U μ ν f=
      (1024:ℝ) • f+
        (curvatureDefect j U μ ν f+windingDefect j U μ ν f)+
        (kernelCurvature (fun z=>complementKernel n j μ ν 0 z) U f+
          kernelWinding (fun z=>complementKernel n j μ ν 0 z) U f) := by
  rw [referenceGram_decomposition,complementGram,kernelGram_decomposition]
  have h := complement_wrapped n j U μ ν f
  linear_combination (norm := abel) h


lemma complementGram_nonneg {n : ℕ} (j : ℕ) (U : Link 4 n → SU2) (μ ν : Fin 4)
    (f : WilsonCovariantEnergy.Field n) : 0≤pairing f (complementGram j U μ ν f) :=
  kernelGram_nonneg _ U f

/-- The positive complementary factor pays both reference-Gram defects at
 the original fixed spatial rate. No noncommuting filter is diagonalized. -/
theorem referenceGram_complement_error {n : ℕ} (η : ℝ) (hη : 0≤η) (hη' : η≤responseRate/4)
    (o : Site 4 n) (j : ℕ) (U : Link 4 n → SU2) (μ ν : Fin 4)
    (θ : ℝ) (hθ : 0≤θ) (hreg : Regular U θ) (f : WilsonCovariantEnergy.Field n) :
    weightedNorm η o
      (wilsonReserve • f+referenceGram j U μ ν f+complementGram j U μ ν f-(1024:ℝ) • f)≤
      2*(θ*curvatureBudget+windingBudget*Real.exp (-factorDecayRate*(n+3:ℝ)/8))*weightedNorm η o f := by
  let g := fun z=>complementKernel n j μ ν 0 z
  have hd : ∀ y,‖g y‖≤80000*Real.exp (-factorDecayRate*dist ((0:Site 4 n),(0:Fin 4)) (y,(0:Fin 4))) :=
    fun y=>complementKernel_exp_decay n j μ ν 0 y
  have hc := kernelCurvature_weighted g hd η hη hη' o U θ hθ hreg f
  have hw := kernelWinding_weighted g hd η hη hη' o U f
  have he : complementGram j U μ ν f+principalFilter j U μ ν f-(1024:ℝ) • f=
      kernelCurvature g U f+kernelWinding g U f := by
    rw [complementGram,kernelGram_decomposition]
    have h := complement_wrapped n j U μ ν f
    change kernelWrapped g U f+principalFilter j U μ ν f=(1024:ℝ) • f at h
    linear_combination (norm := abel) h
  have hcomp : weightedNorm η o
      (complementGram j U μ ν f+principalFilter j U μ ν f-(1024:ℝ) • f)≤
      (θ*curvatureBudget+windingBudget*Real.exp (-factorDecayRate*(n+3:ℝ)/8))*weightedNorm η o f := by
    rw [he]
    exact (weightedNorm_add_le η o _ _).trans ((add_le_add hc hw).trans_eq (by ring))
  have hsplit : wilsonReserve • f+referenceGram j U μ ν f+complementGram j U μ ν f-(1024:ℝ) • f=
      (wilsonReserve • f+referenceGram j U μ ν f-principalFilter j U μ ν f)+
        (complementGram j U μ ν f+principalFilter j U μ ν f-(1024:ℝ) • f) := by abel
  rw [hsplit]
  exact (weightedNorm_add_le η o _ _).trans
    ((add_le_add (referenceGram_principal_error η hη hη' o j U μ ν θ hθ hreg f) hcomp).trans_eq (by ring))

/-- A uniform upper bound for the actual reference quadratic form; the
 discarded complementary Gram is nonnegative at every SU(2) background. -/
theorem referenceGram_quadratic_upper {n : ℕ} (j : ℕ) (U : Link 4 n → SU2) (μ ν : Fin 4)
    (θ : ℝ) (hθ : 0≤θ) (hreg : Regular U θ) (f : WilsonCovariantEnergy.Field n) :
    pairing f (wilsonReserve • f+referenceGram j U μ ν f)≤
      (1024+2*(θ*curvatureBudget+windingBudget*Real.exp (-factorDecayRate*(n+3:ℝ)/8)))*energy f := by
  let δ := θ*curvatureBudget+windingBudget*Real.exp (-factorDecayRate*(n+3:ℝ)/8)
  let e := wilsonReserve • f+referenceGram j U μ ν f+complementGram j U μ ν f-(1024:ℝ) • f
  have hn := referenceGram_complement_error 0 le_rfl (by have h:=responseRate_pos;positivity)
    (0:Site 4 n) j U μ ν θ hθ hreg f
  simp only [weightedNorm_zero] at hn
  change countingNorm e≤2*δ*countingNorm f at hn
  have hp : pairing f e≤2*δ*energy f := by
    calc
      _≤|pairing f e| := le_abs_self _
      _≤countingNorm f*countingNorm e := pairing_countingNorm_le f e
      _≤countingNorm f*(2*δ*countingNorm f) :=
        mul_le_mul_of_nonneg_left hn (countingNorm_nonneg _)
      _=_ := by rw [←countingNorm_sq];ring
  have he : pairing f e=pairing f (wilsonReserve • f+referenceGram j U μ ν f)+
      pairing f (complementGram j U μ ν f)-1024*energy f := by
    simp only [e,pairing_sub_right,pairing_add_right,pairing_smul_right,pairing_self]
  have hpos := complementGram_nonneg j U μ ν f
  rw [he] at hp
  change _≤(1024+2*δ)*energy f
  nlinarith only [hp,hpos]

/-- The resulting actual covariant reference Gram has a small operator
 upper constant; only curvature and winding defects enter its remainder. -/
theorem referenceGram_counting_bound {n : ℕ} (j : ℕ) (U : Link 4 n → SU2) (μ ν : Fin 4)
    (θ : ℝ) (hθ : 0≤θ) (hreg : Regular U θ) (f : WilsonCovariantEnergy.Field n) :
    countingNorm (referenceGram j U μ ν f)≤
      (1024+2*(θ*curvatureBudget+windingBudget*Real.exp (-factorDecayRate*(n+3:ℝ)/8)))*countingNorm f := by
  let M := 1024+2*(θ*curvatureBudget+windingBudget*Real.exp (-factorDecayRate*(n+3:ℝ)/8))
  have hM : 0≤M := by dsimp [M];positivity [curvatureBudget_pos,windingBudget_pos]
  rw [←kernelGram_reference]
  apply kernelGram_norm_le_of_quadratic _ U M hM
  intro g
  rw [kernelGram_reference]
  have h := referenceGram_quadratic_upper j U μ ν θ hθ hreg g
  rw [pairing_add_right,pairing_smul_right,pairing_self] at h
  have hr : 0≤wilsonReserve*energy g := mul_nonneg wilsonReserve_pos.le (sum_nonneg (fun _ _=>sq_nonneg _))
  change _≤M*energy g at h
  linarith only [h,hr]


def defectBudget (n : ℕ) (θ : ℝ) : ℝ :=
  θ*curvatureBudget+windingBudget*Real.exp (-factorDecayRate*(n+3:ℝ)/8)

lemma defectBudget_nonneg (n : ℕ) {θ : ℝ} (hθ : 0≤θ) : 0≤defectBudget n θ := by
  unfold defectBudget
  positivity [curvatureBudget_pos,windingBudget_pos]

lemma thermal_defect_le {n : ℕ} (p ε β : ℝ) (hp : 0≤p) (hε : 0<ε) (hβ : 1≤β)
    (hfloor : (2*curvatureBudget*p/ε)^2≤β) (hside : windingSideFloor ε≤(n+3:ℝ)) :
    defectBudget n (p/Real.sqrt β)≤ε := by
  have hβp : 0<β := by linarith
  have hs : 0<Real.sqrt β := Real.sqrt_pos.mpr hβp
  have hh : 2*curvatureBudget*p/ε≤Real.sqrt β := by
    apply (sq_le_sq₀ (by positivity [curvatureBudget_pos]) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hβp.le]
    exact hfloor
  have hc : (p/Real.sqrt β)*curvatureBudget≤ε/2 := by
    have h := (div_le_iff₀ hε).mp hh
    have h' : (2*curvatureBudget*p)/Real.sqrt β≤ε :=
      (div_le_iff₀ hs).mpr (by simpa only [mul_comm] using h)
    calc
      _=((2*curvatureBudget*p)/Real.sqrt β)/2 := by ring
      _≤ε/2 := div_le_div_of_nonneg_right h' (by norm_num)
  have hw := winding_small hε hside
  unfold defectBudget
  linarith only [hc,hw]

/-- The covariantized principal coefficient inherits a small counting
 operator bound from the positive complementary Grams. -/
theorem principalFilter_counting_bound {n : ℕ} (j : ℕ) (U : Link 4 n → SU2) (μ ν : Fin 4)
    (θ : ℝ) (hθ : 0≤θ) (hreg : Regular U θ) (f : WilsonCovariantEnergy.Field n) :
    countingNorm (principalFilter j U μ ν f)≤
      (1024+wilsonReserve+3*defectBudget n θ)*countingNorm f := by
  let e := wilsonReserve • f+referenceGram j U μ ν f-principalFilter j U μ ν f
  have he := referenceGram_principal_error 0 le_rfl (by have h:=responseRate_pos;positivity)
    (0:Site 4 n) j U μ ν θ hθ hreg f
  simp only [weightedNorm_zero] at he
  change countingNorm e≤defectBudget n θ*countingNorm f at he
  have hg := referenceGram_counting_bound j U μ ν θ hθ hreg f
  change countingNorm (referenceGram j U μ ν f)≤(1024+2*defectBudget n θ)*countingNorm f at hg
  have hsplit : principalFilter j U μ ν f=(wilsonReserve • f+referenceGram j U μ ν f)+ -e := by
    dsimp only [e]
    abel
  rw [hsplit]
  calc
    _≤countingNorm (wilsonReserve • f+referenceGram j U μ ν f)+countingNorm (-e) :=
      countingNorm_add_le (wilsonReserve • f+referenceGram j U μ ν f) (-e)
    _≤(countingNorm (wilsonReserve • f)+countingNorm (referenceGram j U μ ν f))+countingNorm e := by
      rw [countingNorm_neg]
      exact add_le_add
        (countingNorm_add_le (wilsonReserve • f) (referenceGram j U μ ν f)) le_rfl
    _=wilsonReserve*countingNorm f+countingNorm (referenceGram j U μ ν f)+countingNorm e := by
      rw [countingNorm_smul,abs_of_pos wilsonReserve_pos]
    _≤wilsonReserve*countingNorm f+(1024+2*defectBudget n θ)*countingNorm f+
        defectBudget n θ*countingNorm f := add_le_add (add_le_add le_rfl hg) he
    _=_ := by ring

/-- The thermal floor and explicit side threshold precede the volume and
 field; the reference Gram and principal operator are uniformly bounded. -/
theorem principalFilter_counting_thermal {n : ℕ} (p ε β : ℝ)
    (hp : 0≤p) (hε : 0<ε) (hβ : 1≤β)
    (hfloor : (2*curvatureBudget*p/ε)^2≤β)
    (hside : windingSideFloor ε≤(n+3:ℝ)) (j : ℕ)
    (U : Link 4 n → SU2) (hreg : Regular U (p/Real.sqrt β))
    (μ ν : Fin 4) (f : WilsonCovariantEnergy.Field n) :
    countingNorm (referenceGram j U μ ν f)≤(1024+2*ε)*countingNorm f ∧
    countingNorm (principalFilter j U μ ν f)≤(1024+wilsonReserve+3*ε)*countingNorm f := by
  have hβp : 0<β := by linarith
  have hθ : 0≤p/Real.sqrt β := div_nonneg hp (Real.sqrt_nonneg _)
  have hd := thermal_defect_le p ε β hp hε hβ hfloor hside
  constructor
  · exact (referenceGram_counting_bound j U μ ν _ hθ hreg f).trans
      (mul_le_mul_of_nonneg_right (by dsimp only [defectBudget] at hd;linarith) (countingNorm_nonneg f))
  · exact (principalFilter_counting_bound j U μ ν _ hθ hreg f).trans
      (mul_le_mul_of_nonneg_right (by linarith) (countingNorm_nonneg f))

end Mettapedia.QuantumTheory.YangMills.WilsonCovariantPrincipalBound
