import Mettapedia.QuantumTheory.YangMills.WilsonGaussianSources
import Mettapedia.QuantumTheory.YangMills.SU2FlatGaussianSchur
import Mettapedia.QuantumTheory.YangMills.WilsonCurvatureFactorization
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedGaussianAnalytic

/-!
# Physical source response along the averaged Wilson Gaussian history

At the identity background an axial Fourier probe has an exact rooted
representative for the ordered block. Solving the normal equation and
composing these probes keeps the variance of every soft step. The dyadic
filter converts the oldest difference to the retained difference. The
remaining inverse Maxwell factor makes the oldest absolute curvature
count grow as four to the number of older steps.

The elementary current source is the actual Wilson reserve curvature row.
At fixed side six and parent side three the Gaussian columns have unbounded
total oldest-link motion, although their matched kinetic cost is at most one.
This calculation concerns the stationary history of the quadratic reference.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 700000
noncomputable section

open Finset Filter
open scoped Classical ComplexOrder Matrix
namespace Mettapedia.QuantumTheory.YangMills.WilsonGaussianHistoryResponse

open StrongCouplingCrossing WilsonDyadicGeometry WilsonMaxwellBlock
open SU2WilsonAveragedAlias SU2WilsonAveragedFourier SU2WilsonAveragedGaugeCoordinates
open SU2WilsonAveragedGaugePropagator SU2WilsonAveragedPropagatorChain
open SU2WilsonAveragedGaussianNoise SU2WilsonAveragedGaussianPrecision
open SU2WilsonAveragedTemporal SU2WilsonAveragedGaussianAnalytic

/-! ## Axial block symbols -/

private lemma rawSymbol_axial {n : ℕ}
    (χ : AddChar (Site 4 (doubleIndex n)) ℂ) (axis transverse : Fin 4)
    (htransverse : transverse ≠ axis) (hχ : ∀ ν, ν ≠ axis → χ (step ν) = 1) :
    rawSymbol (fun _ => 1) χ transverse = 1 + χ (step axis) := by
  have hprod : (∏ ν : Fin 4, (1 + χ (step ν))) = 8 * (1 + χ (step axis)) := by
    rw [←Finset.prod_erase_mul _ _ (Finset.mem_univ axis)]
    rw [show (∏ ν ∈ (univ : Finset (Fin 4)).erase axis, (1 + χ (step ν))) = 8 by
      rw [Finset.prod_congr rfl (g := fun _ => (2 : ℂ))]
      · simp [Finset.card_erase_of_mem (Finset.mem_univ axis)]
        norm_num
      · intro ν hν
        rw [hχ ν (Finset.ne_of_mem_erase hν)]
        norm_num]
  rw [rawSymbol_character_product]
  simp only [one_mul]
  rw [hprod,hχ _ htransverse]
  ring

/-- The actual product of block symbols converts the oldest axial difference
to the current difference. The transverse link direction fixes the polarization. -/
theorem longRawSymbol_axial_mul_difference (n J : ℕ)
    (χ : AddChar (Site 4 (scaleIndex n J)) ℂ) (axis transverse : Fin 4)
    (htransverse : transverse ≠ axis) (hχ : ∀ ν, ν ≠ axis → χ (step ν) = 1) :
    longRawSymbol n (fun _ _ => 1) J χ transverse * (χ (step axis) - 1) =
      longRestrictChar n J χ (step axis) - 1 := by
  induction J with
  | zero => exact one_mul _
  | succ J ih =>
    have hstep (ν : Fin 4) : restrictChar χ (step ν) = χ (step ν)^2 :=
      restrictChar_step (n := scaleIndex n J) χ ν
    have hh : ∀ ν, ν ≠ axis → restrictChar χ (step ν) = 1 := by
      intro ν hν
      rw [hstep,hχ ν hν]
      norm_num
    rw [longRawSymbol,longRestrictChar]
    simp only [one_pow]
    have htel : (1 + χ (step axis)) * (χ (step axis) - 1) =
        restrictChar χ (step axis) - 1 := by rw [hstep]; ring
    calc
      _ = longRawSymbol n (fun _ _ => 1) J (restrictChar χ) transverse *
          ((1 + χ (step axis)) * (χ (step axis) - 1)) := by
        rw [←mul_assoc,rawSymbol_axial χ axis transverse htransverse hχ]
        rfl
      _ = longRawSymbol n (fun _ _ => 1) J (restrictChar χ) transverse *
          (restrictChar χ (step axis) - 1) :=
        congrArg (_ * ·) htel
      _ = _ := ih (restrictChar χ) hh

/-- The unit phase of the transverse curl is the same on the compatible
principal branch whenever the starting transverse phase is one. -/
theorem principalChar_step_eq_one (n : ℕ) (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4)
    (hψ : ψ (step μ) = 1) (J : ℕ) :
    principalChar n (fun _ _ => 1) J ψ (step μ) = 1 := by
  induction J with
  | zero => exact hψ
  | succ J ih =>
    let z := principalChar n (fun _ _ => 1) (J+1) ψ (step μ)
    have hsq : z^2 = 1 := by
      have h := principalPhase_square n (fun _ _ => 1) (fun _ _ => by norm_num) J ψ μ
      simpa only [z,principalPhase,one_pow,one_mul,ih] using h
    have hzre : 0 ≤ z.re := by
      simpa only [z,principalPhase,one_pow,one_mul] using
        principalPhase_re n (fun _ _ => 1) J ψ μ
    have hz : (z-1)*(z+1)=0 := by
      calc
        _ = z^2-1 := by ring
        _ = _ := by rw [hsq,sub_self]
    rcases mul_eq_zero.mp hz with h | h
    · exact sub_eq_zero.mp h
    · have hz := congrArg Complex.re (eq_neg_of_add_eq_zero_left h)
      simp only [Complex.neg_re, Complex.one_re] at hz
      linarith

/-- Upper bound on the axial propagator times the principal scaled
Laplacian. It uses the complete 16-alias propagation, including its accumulated
soft noise at width four. -/
theorem principal_scalar_cost_le (n j : ℕ) (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) :
    scaledLaplacian n (fun _ _ => 1) (j+1) ψ *
      (diagonalFlow n 4 (fun _ _ => 1) j (barePropagator (fun _ => 1)) ψ μ).re ≤ 33 := by
  have hunit : ∀ (k : ℕ) (ν : Fin 4), ‖(1 : ℂ)‖ = 1 := by intros; exact norm_one
  have hpow : ∀ (k : ℕ) (ν : Fin 4), (1 : ℂ)^2 = 1 := by intros; norm_num
  let u : ℕ → Fin 4 → ℂ := fun _ _ => 1
  have hfrac := diagonalFlow_eq_principal_fraction n u hunit hpow j ψ μ
  simp only [u,one_pow] at hfrac
  rw [hfrac,Complex.ofReal_re]
  let r := scaledLaplacian n (fun _ _ => 1) (j+1) ψ
  have hr : 0 ≤ r := sum_nonneg (fun _ _ => sq_nonneg _)
  have hrup : r ≤ 64 := by
    have h := scaledLaplacian_le n u hunit hpow (j+1) ψ
    have h' := coarseLaplacian_le_sixteen n u hunit ψ
    linarith only [h,h']
  have hcu := (cellFilter_bounds n u hunit hpow (j+1) ψ).2
  have hpu := (principalMean_sq_bounds n u hunit hpow (j+1) ψ μ).2
  have hreg := (regularPart_bounds n u hunit hpow j ψ μ).2
  rcases eq_or_lt_of_le hr with h | h
  · change r * _ ≤ _
    rw [←h,zero_mul]
    norm_num
  · change r * (_ / r + _) ≤ _
    rw [mul_add,mul_div_cancel₀ _ h.ne']
    have hf : cellFilter n u (j+1) ψ * ‖principalMean n u (j+1) ψ μ‖^2 ≤ 1 := by
      nlinarith [mul_le_mul_of_nonneg_right hcu (sq_nonneg ‖principalMean n u (j+1) ψ μ‖)]
    have hg : r * regularPart n u j ψ μ ≤ 32 :=
      (mul_le_mul_of_nonneg_left hreg hr).trans (by linarith only [hrup])
    linarith only [hf,hg]


/-! ## Rooted stationary projection -/

open SU2WilsonAveragedRooted SU2WilsonAveragedGaussian SU2WilsonAveragedSchur
open SU2WilsonAveragedStiffness
open Mettapedia.ProbabilityTheory.GaussianQuadraticElimination

/-- A unit-amplitude Bloch wave in one link direction. -/
def polarizedWave {n : ℕ} (χ : AddChar (Site 4 n) ℂ) (μ : Fin 4) :
    Link 4 n → ℂ :=
  linkMode χ (Pi.single μ (1 : ℂ))

/-- The counting-measure pairing with a polarized wave. -/
def polarizedProjection {n : ℕ} (χ : AddChar (Site 4 n) ℂ) (μ : Fin 4)
    (a : Link 4 n → ℂ) : ℂ :=
  star (polarizedWave χ μ) ⬝ᵥ a

theorem exists_orderedBlock_probe {n : ℕ}
    (χ : AddChar (Site 4 (doubleIndex n)) ℂ) (μ : Fin 4) :
    ∃ z : RootIndex n → ℂ, ∃ φ : Site 4 (doubleIndex n) → ℂ,
      extendL n z =
        polarizedWave χ μ + MaxwellAveragedBackground.gradient (fun _ => 1) φ ∧
      rootBlockMatrix n (fun _ => 1) *ᵥ z =
        rawSymbol (fun _ => 1) χ μ • polarizedWave (restrictChar χ) μ := by
  let ψ := restrictChar χ
  let ζ : Fin 4 → ℂ := fun _ => 1
  let e : Fin 4 → ℂ := Pi.single μ (1 : ℂ)
  let a : Cell.Corner → Fin 4 → ℂ := fun δ ν => χ (offset n δ) * e ν
  let c := connectorMean ζ a
  let h := rootPotential ζ a c
  let b := a + cellGradient ψ ζ h
  let x : FreeCell → ℂ := fun i => b i.val.1 i.val.2
  have hb := root_profile_tree ψ ζ (fun _ => one_ne_zero) a c
  have hx : freeProfile x = b := freeProfile_restrict b hb
  refine ⟨modeNoise ψ x,scalarAmplitude ψ h,?_,?_⟩
  · change SU2WilsonAveragedCartanJets.extendFree n (modeNoise ψ x) = _
    rw [extendFree_modeNoise, hx,gradient_amplitude]
    funext l
    have ha := congrFun (amplitude_character χ ψ rfl) l
    change ψ (lowerSite l.1) * χ (offset n (parity l.1)) = χ l.1 at ha
    change ψ (lowerSite l.1) *
      (χ (offset n (parity l.1)) * e l.2 + cellGradient ψ ζ h (parity l.1) l.2) =
      χ l.1 * e l.2 + ψ (lowerSite l.1) * cellGradient ψ ζ h (parity l.1) l.2
    rw [mul_add,←mul_assoc,ha]
  · rw [rootBlockMatrix_mode]
    funext l
    rw [cellBlockMatrix_mulVec]
    change ψ l.1 * cellBlockL ψ ζ x l.2 = _
    rw [cellBlockL_apply,hx]
    have hblock : cellBlock ψ ζ b l.2 = rawSymbol ζ χ l.2 * e l.2 := by
      rw [root_profile_block ψ ζ (fun _ => one_ne_zero) a c l.2]
      unfold anchoredBlock
      change cellBlock ψ ζ a l.2 - coarseGradient ψ ζ l.2*c +
        coarseGradient ψ ζ l.2*c = _
      rw [sub_add_cancel,cellBlock_character χ ψ rfl ζ e]
    rw [hblock]
    change ψ l.1 * (rawSymbol ζ χ l.2 * e l.2) =
      rawSymbol ζ χ μ * (ψ l.1 * e l.2)
    by_cases hl : l.2 = μ
    · rw [hl]
      ring
    · simp [e,hl]

private lemma schur_normal {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix ι ι ℂ) (Q : Matrix κ ι ℂ)
    (α : ℝ) (hH : (A + (α:ℂ) • (Q.conjTranspose*Q)).PosDef) (v : κ → ℂ) :
    let H := A + (α:ℂ) • (Q.conjTranspose*Q)
    A *ᵥ minimizer H Q α v =
      Q.conjTranspose *ᵥ (((α:ℂ) • 1 - (α:ℂ)^2 • (Q*H⁻¹*Q.conjTranspose)) *ᵥ v) := by
  let H := A + (α:ℂ) • (Q.conjTranspose*Q)
  let m := minimizer H Q α v
  have hm := minimizer_stationary H Q α hH v
  change (A+(α:ℂ) • (Q.conjTranspose*Q)) *ᵥ m =
      (α:ℂ) • (Q.conjTranspose *ᵥ v) at hm
  rw [Matrix.add_mulVec,Matrix.smul_mulVec,←Matrix.mulVec_mulVec] at hm
  change A *ᵥ m = _
  refine (eq_sub_of_add_eq hm).trans ?_
  simp only [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
    ←Matrix.mulVec_mulVec,Matrix.mulVec_sub,Matrix.mulVec_smul]
  refine congrArg₂ (fun x y : ι → ℂ => x - y) rfl ?_
  dsimp only [m,minimizer]
  simp only [Matrix.mulVec_smul,smul_smul,pow_two]
  rfl

private lemma stationaryRoot_normal (n : ℕ) (α : ℝ) (ζ : Fin 4 → ℂ)
    (A : Matrix (Link 4 (doubleIndex n)) (Link 4 (doubleIndex n)) ℂ)
    (hH : (conditionalPrecision n α ζ A).PosDef) (v : Link 4 n → ℂ) :
    (extendMatrix n).conjTranspose *ᵥ
        (A *ᵥ extendL n (stationaryRoot n α ζ A v)) =
      (rootBlockMatrix n ζ).conjTranspose *ᵥ (eliminatedPrecision n α ζ A *ᵥ v) := by
  have h := schur_normal ((extendMatrix n).conjTranspose*A*extendMatrix n)
    (rootBlockMatrix n ζ) α hH v
  change ((extendMatrix n).conjTranspose*A*extendMatrix n) *ᵥ
      stationaryRoot n α ζ A v =
    (rootBlockMatrix n ζ).conjTranspose *ᵥ (eliminatedPrecision n α ζ A *ᵥ v) at h
  simpa only [←Matrix.mulVec_mulVec,extendMatrix_mulVec] using h

/-- Exact projection of the stationary mean in one block step. The hypotheses
describe an actual fine and coarse eigenmode and gauge invariance of the input
quadratic. The coefficient uses the ordered-path block. -/
theorem stationaryRoot_polarizedProjection (n : ℕ) (α : ℝ)
    (A : Matrix (Link 4 (doubleIndex n)) (Link 4 (doubleIndex n)) ℂ)
    (hA : A.IsHermitian) (hH : (conditionalPrecision n α (fun _ => 1) A).PosDef)
    (hgradient : ∀ φ, A *ᵥ MaxwellAveragedBackground.gradient (fun _ => 1) φ = 0)
    (χ : AddChar (Site 4 (doubleIndex n)) ℂ) (μ : Fin 4) (w w' : ℝ)
    (hfine : A *ᵥ polarizedWave χ μ = (w:ℂ) • polarizedWave χ μ)
    (hcoarse : (eliminatedPrecision n α (fun _ => 1) A).IsHermitian)
    (hcoarseWave : eliminatedPrecision n α (fun _ => 1) A *ᵥ polarizedWave (restrictChar χ) μ =
      (w':ℂ) • polarizedWave (restrictChar χ) μ) (v : Link 4 n → ℂ) :
    (w:ℂ) * polarizedProjection χ μ (extendL n (stationaryRoot n α (fun _ => 1) A v)) =
      star (rawSymbol (fun _ => 1) χ μ) * (w':ℂ) *
        polarizedProjection (restrictChar χ) μ v := by
  obtain ⟨z,φ,hz,hBz⟩ := exists_orderedBlock_probe χ μ
  have he := congrArg (fun x => star z ⬝ᵥ x) (stationaryRoot_normal n α (fun _ => 1) A hH v)
  simp only [←adjoint_dot,extendMatrix_mulVec,hBz] at he
  have hAz : A *ᵥ extendL n z = (w:ℂ) • polarizedWave χ μ := by
    rw [hz,Matrix.mulVec_add,hgradient,add_zero,hfine]
  rw [←hA.eq] at hAz
  calc
    _ = star (A.conjTranspose *ᵥ extendL n z) ⬝ᵥ
          extendL n (stationaryRoot n α (fun _ => 1) A v) := by
      rw [hAz,star_smul,Complex.star_def,Complex.conj_ofReal,smul_dotProduct,smul_eq_mul,polarizedProjection]
    _ = star (extendL n z) ⬝ᵥ (A *ᵥ extendL n (stationaryRoot n α (fun _ => 1) A v)) := by
      rw [adjoint_dot,Matrix.conjTranspose_conjTranspose]
    _ = star (rawSymbol (fun _ => 1) χ μ • polarizedWave (restrictChar χ) μ) ⬝ᵥ
          (eliminatedPrecision n α (fun _ => 1) A *ᵥ v) := he
    _ = _ := by
      have hparent :
          star (polarizedWave (restrictChar χ) μ) ⬝ᵥ
              (eliminatedPrecision n α (fun _ => 1) A *ᵥ v) =
          (w':ℂ) * polarizedProjection (restrictChar χ) μ v := by
        have h := adjoint_dot (eliminatedPrecision n α (fun _ => 1) A)
          (polarizedWave (restrictChar χ) μ) v
        rw [hcoarse.eq,hcoarseWave,star_smul,Complex.star_def,Complex.conj_ofReal,
          smul_dotProduct,smul_eq_mul] at h
        exact h.symm
      rw [star_smul,smul_dotProduct,smul_eq_mul,hparent]
      ring


private lemma referenceSymbol_gradient {n : ℕ}
    (D : AddChar (Site 4 n) ℂ → Fin 4 → ℂ)
    (hD : ∀ χ μ, 0 < D χ μ) (χ : AddChar (Site 4 n) ℂ) :
    referencePrecisionFamily D χ *ᵥ modeGradient (fun _ => 1) χ = 0 := by
  by_cases hχ : χ = 1
  · rw [referencePrecisionFamily,ite_eq_left hχ,Matrix.zero_mulVec]
  · let d := modeGradient (fun _ => 1) χ
    let w := fun μ => (D χ μ)⁻¹
    let u := ∑ μ : Fin 4, star (d μ)*w μ*d μ
    have hu : u ≠ 0 := ne_of_gt (Mettapedia.ProbabilityTheory.GaussianGaugeElimination.weightedGradient_pos d w
      (fun μ => inv_pos.mpr (hD _ μ)) (modeGradient_one_nonzero χ hχ))
    rw [referencePrecisionFamily,ite_eq_right hχ,precisionFamily]
    change modePrecision d w *ᵥ d = 0
    funext μ
    simp only [modePrecision,Matrix.sub_mulVec,Pi.sub_apply,Matrix.mulVec_diagonal]
    change w μ*d μ - (∑ ν : Fin 4, w μ*d μ*u⁻¹*star (d ν)*w ν*d ν) = 0
    have hs : (∑ ν : Fin 4, w μ*d μ*u⁻¹*star (d ν)*w ν*d ν) =
        w μ*d μ*u⁻¹*u := by
      rw [show u = ∑ ν : Fin 4,star (d ν)*w ν*d ν from rfl,mul_sum]
      apply sum_congr rfl
      intro ν _
      ring
    rw [hs,mul_assoc (w μ*d μ),inv_mul_cancel₀ hu,mul_one,sub_self]

private lemma referenceSymbol_polarized {n : ℕ}
    (D : AddChar (Site 4 n) ℂ → Fin 4 → ℂ)
    (hD : ∀ χ μ, 0 < D χ μ)
    (χ : AddChar (Site 4 n) ℂ) (hχ : χ ≠ 1) (μ : Fin 4)
    (hμ : χ (step μ) = 1) :
    referencePrecisionFamily D χ *ᵥ Pi.single μ (1:ℂ) =
      (↑((D χ μ)⁻¹).re : ℂ) • Pi.single μ (1:ℂ) := by
  let d := modeGradient (fun _ => 1) χ
  have hd : d μ = 0 := by simp [d,modeGradient,hμ]
  rw [referencePrecisionFamily,ite_eq_right hχ,precisionFamily,Matrix.mulVec_single_one]
  ext ν
  have hre : ((↑((D χ μ)⁻¹).re : ℂ)) = (D χ μ)⁻¹ := by
    apply Complex.ext
    · rfl
    · exact (Complex.le_def.mp (inv_pos.mpr (hD χ μ)).le).2
  change modePrecision d (fun ν => (D χ ν)⁻¹) ν μ = _
  rw [hre]
  simp only [modePrecision,Matrix.sub_apply,Matrix.of_apply,hd,star_zero,mul_zero,
    Matrix.diagonal_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
  by_cases he : ν=μ
  · subst ν
    simp
  · simp [he]

private lemma gradient_decomposition (n : ℕ) (φ : Site 4 n → ℂ) :
    MaxwellAveragedBackground.gradient (fun _ => 1) φ =
      ∑ χ : AddChar (Site 4 n) ℂ,
        ((AddChar.complexBasis (Site 4 n)).equivFun φ χ) •
          linkMode χ (modeGradient (fun _ => 1) χ) := by
  let c := (AddChar.complexBasis (Site 4 n)).equivFun φ
  have hc (x : Site 4 n) : φ x = ∑ χ : AddChar (Site 4 n) ℂ, c χ * χ x := by
    have h := congrFun ((AddChar.complexBasis (Site 4 n)).equivFun.symm_apply_apply φ) x
    rw [Module.Basis.equivFun_symm_apply] at h
    simpa only [Fintype.sum_apply,Pi.smul_apply,smul_eq_mul,AddChar.complexBasis_apply,c] using h.symm
  funext l
  rw [MaxwellAveragedBackground.gradient,one_mul,hc (l.1+step l.2),hc l.1,←sum_sub_distrib]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,linkMode,modeGradient,one_mul,
    AddChar.map_add_eq_mul]
  apply sum_congr rfl
  intro χ _
  change _ = c χ * (χ l.1*(χ (step l.2)-1))
  ring

private lemma referenceMatrix_gradient (n : ℕ)
    (D : AddChar (Site 4 n) ℂ → Fin 4 → ℂ) (hD : ∀ χ μ, 0 < D χ μ)
    (φ : Site 4 n → ℂ) :
    multiplier n (referencePrecisionFamily D) *ᵥ
      MaxwellAveragedBackground.gradient (fun _ => 1) φ = 0 := by
  rw [gradient_decomposition]
  simp only [Matrix.mulVec_sum,Matrix.mulVec_smul,multiplier_linkMode,
    referenceSymbol_gradient D hD]
  funext l
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,linkMode,Pi.zero_apply,mul_zero,sum_const_zero]

private lemma referenceMatrix_wave (n : ℕ)
    (D : AddChar (Site 4 n) ℂ → Fin 4 → ℂ) (hD : ∀ χ μ, 0 < D χ μ)
    (χ : AddChar (Site 4 n) ℂ) (hχ : χ ≠ 1) (μ : Fin 4) (hμ : χ (step μ) = 1) :
    multiplier n (referencePrecisionFamily D) *ᵥ polarizedWave χ μ =
      (↑((D χ μ)⁻¹).re : ℂ) • polarizedWave χ μ := by
  rw [polarizedWave,multiplier_linkMode,referenceSymbol_polarized D hD χ hχ μ hμ]
  funext l
  simp only [linkMode,Pi.smul_apply,smul_eq_mul]
  ring

private lemma referenceStep_matrix (n : ℕ) (α : ℝ) (hα : 0 < α)
    (D : AddChar (Site 4 (doubleIndex n)) ℂ → Fin 4 → ℂ)
    (hD : ∀ χ μ, 0 < D χ μ)
    (hH : (conditionalPrecision n α (fun _ => 1)
      (multiplier (doubleIndex n) (referencePrecisionFamily D))).PosDef) :
    eliminatedPrecision n α (fun _ => 1) (multiplier (doubleIndex n) (referencePrecisionFamily D)) =
      multiplier n (referencePrecisionFamily (propagatorStep α (fun _ => 1) D)) := by
  rw [eliminatedPrecision_eq_multiplier n α _ _ hH,generated_referencePrecisionFamily hα D hD]


open SU2WilsonAveragedRootedHistory
open SU2WilsonAveragedHaarFrames (freeEdge)
open SU2WilsonAveragedCartanJets (finestAmplitude)

/-- The stationary root noises of the complete quadratic history. Each
primitive read uses the precision obtained by eliminating the older levels. -/
def stationaryNoise (n : ℕ) (α : ℝ) :
    (j : ℕ) → Matrix (Link 4 (scaleIndex n (j+1))) (Link 4 (scaleIndex n (j+1))) ℂ →
      (Link 4 n → ℂ) → NoiseIndex n j → ℂ
  | 0,A,v => stationaryRoot n α (fun _ => 1) A v
  | j+1,A,v =>
    let m := stationaryNoise n α j
      (eliminatedPrecision (scaleIndex n (j+1)) α (fun _ => 1) A) v
    Sum.elim m (stationaryRoot (scaleIndex n (j+1)) α (fun _ => 1) A (finestAmplitude n j m))

private lemma referenceStep_polarizedProjection (n : ℕ) (α : ℝ) (hα : 0 < α)
    (D : AddChar (Site 4 (doubleIndex n)) ℂ → Fin 4 → ℂ)
    (hD : ∀ χ μ, 0 < D χ μ)
    (hA : (multiplier (doubleIndex n) (referencePrecisionFamily D)).IsHermitian)
    (hH : (conditionalPrecision n α (fun _ => 1)
      (multiplier (doubleIndex n) (referencePrecisionFamily D))).PosDef)
    (χ : AddChar (Site 4 (doubleIndex n)) ℂ) (hχ : restrictChar χ ≠ 1)
    (μ : Fin 4) (hμ : χ (step μ) = 1) (v : Link 4 n → ℂ) :
    (((D χ μ)⁻¹).re : ℂ) * polarizedProjection χ μ
      (extendL n (stationaryRoot n α (fun _ => 1)
        (multiplier (doubleIndex n) (referencePrecisionFamily D)) v)) =
      star (rawSymbol (fun _ => 1) χ μ) *
        (((propagatorStep α (fun _ => 1) D (restrictChar χ) μ)⁻¹).re : ℂ) *
        polarizedProjection (restrictChar χ) μ v := by
  have he := referenceStep_matrix n α hα D hD hH
  have hχ' : χ ≠ 1 := by
    intro hc
    apply hχ
    rw [hc,restrictChar_one]
  have hμ' : (restrictChar χ) (step μ) = 1 := by
    rw [restrictChar_step,hμ,one_pow]
  have hfine := referenceMatrix_wave _ D hD χ hχ' μ hμ
  have hcoarse := referenceMatrix_wave _ (propagatorStep α (fun _ => 1) D)
    (propagatorStep_pos hα _ D hD) (restrictChar χ) hχ μ hμ'
  rw [←he] at hcoarse
  exact stationaryRoot_polarizedProjection n α _ hA hH (referenceMatrix_gradient _ D hD)
    χ μ _ _ hfine (eliminatedPrecision_isHermitian n α _ _ hA) hcoarse v

private lemma longRestrictChar_one (n : ℕ) : ∀ J,
    longRestrictChar n J (1 : AddChar (Site 4 (scaleIndex n J)) ℂ) = 1
  | 0 => rfl
  | J+1 =>
    (congrArg (longRestrictChar n J) (restrictChar_one (scaleIndex n J))).trans
      (longRestrictChar_one n J)

/-- Exact projection of the complete stationary history onto a single
transverse finest alias. The action weights telescope, with every primitive
block coefficient retained. All pairings use counting measure. -/
theorem stationaryNoise_polarizedProjection (n : ℕ) (α : ℝ) (hα : 0 < α) :
    ∀ j (D : AddChar (Site 4 (scaleIndex n (j+1))) ℂ → Fin 4 → ℂ),
      (∀ χ μ, 0 < D χ μ) →
      (multiplier (scaleIndex n (j+1)) (referencePrecisionFamily D)).IsHermitian →
      (historyPrecision n j α (fun _ _ => 1)
        (multiplier (scaleIndex n (j+1)) (referencePrecisionFamily D))).PosDef →
      ∀ (χ : AddChar (Site 4 (scaleIndex n (j+1))) ℂ), longRestrictChar n (j+1) χ ≠ 1 →
      ∀ (μ : Fin 4), χ (step μ) = 1 →
      ∀ (v : Link 4 n → ℂ),
      (((D χ μ)⁻¹).re : ℂ) * polarizedProjection χ μ (finestAmplitude n j
        (stationaryNoise n α j (multiplier (scaleIndex n (j+1)) (referencePrecisionFamily D)) v)) =
      star (longRawSymbol n (fun _ _ => 1) (j+1) χ μ) *
        (((diagonalFlow n α (fun _ _ => 1) j D (longRestrictChar n (j+1) χ) μ)⁻¹).re : ℂ) *
        polarizedProjection (longRestrictChar n (j+1) χ) μ v := by
  intro j
  induction j with
  | zero =>
    intro D hD hA hH χ hχ μ hμ v
    simp only [historyPrecision_zero,one_pow] at hH
    have h := referenceStep_polarizedProjection n α hα D hD hA hH χ hχ μ hμ v
    simp only [stationaryNoise,finestAmplitude,longRawSymbol,longRestrictChar,diagonalFlow,
      one_pow,one_mul]
    exact h
  | succ j ih =>
    intro D hD hA hH χ hχ μ hμ v
    let A := multiplier (scaleIndex n (j+2)) (referencePrecisionFamily D)
    let next := propagatorStep α (fun _ => 1) D
    let K := multiplier (scaleIndex n (j+1)) (referencePrecisionFamily next)
    let χ' : AddChar (Site 4 (scaleIndex n (j+1))) ℂ := restrictChar χ
    let z := stationaryNoise n α j K v
    let w := finestAmplitude n j z
    have hχ' : χ' ≠ 1 := by
      intro h
      apply hχ
      change longRestrictChar n (j+1) χ' = 1
      rw [h]
      exact longRestrictChar_one n (j+1)
    have hμ' : χ' (step μ) = 1 := by
      have hstep : χ' (step μ) = χ (step μ)^2 :=
        restrictChar_step (n := scaleIndex n (j+1)) χ μ
      rw [hstep,hμ,one_pow]
    have hC : (conditionalPrecision (scaleIndex n (j+1)) α (fun _ => 1) A).PosDef := by
      simpa only [one_pow] using
        SU2WilsonAveragedSchur.conditionalPrecision_posDef n j α (fun _ _ => 1) A hH
    have he : eliminatedPrecision (scaleIndex n (j+1)) α (fun _ => 1) A = K :=
      referenceStep_matrix _ α hα D hD hC
    have hh := historyPrecision_eliminated_posDef n j α (fun _ _ => 1) A hH
    simp only [one_pow] at hh
    change (historyPrecision n j α (fun _ _ => 1)
      (eliminatedPrecision (scaleIndex n (j+1)) α (fun _ => 1) A)).PosDef at hh
    rw [he] at hh
    have hK : K.IsHermitian := he ▸ eliminatedPrecision_isHermitian _ α _ A hA
    have hold := ih next (propagatorStep_pos hα _ D hD) hK hh χ' hχ μ hμ' v
    have hnew := referenceStep_polarizedProjection (scaleIndex n (j+1)) α hα
      D hD hA hC χ hχ' μ hμ w
    change _ * polarizedProjection χ μ
      (extendL (scaleIndex n (j+1)) (stationaryRoot (scaleIndex n (j+1)) α (fun _ => 1) A
        (finestAmplitude n j (stationaryNoise n α j
          (eliminatedPrecision (scaleIndex n (j+1)) α (fun _ => 1) A) v)))) = _
    rw [he]
    calc
      _ = star (rawSymbol (fun _ => 1) χ μ) *
          (((next χ' μ)⁻¹).re : ℂ) * polarizedProjection χ' μ w := hnew
      _ = star (rawSymbol (fun _ => 1) χ μ) *
          ((((next χ' μ)⁻¹).re : ℂ) * polarizedProjection χ' μ w) := mul_assoc _ _ _
      _ = _ := by
        rw [show ((((next χ' μ)⁻¹).re : ℂ) * polarizedProjection χ' μ w) = _ from hold]
        have hlong : longRawSymbol n (fun _ _ => 1) (j+1+1) χ μ =
            longRawSymbol n (fun _ _ => 1) (j+1) χ' μ * rawSymbol (fun _ => 1) χ μ := by
          simp only [longRawSymbol,one_pow]
          rfl
        have hrestrict : longRestrictChar n (j+1+1) χ = longRestrictChar n (j+1) χ' := rfl
        have hflow : diagonalFlow n α (fun _ _=>1) (j+1) D =
            diagonalFlow n α (fun _ _=>1) j next := by
          simp only [diagonalFlow,one_pow]
          rfl
        rw [hlong,hrestrict,hflow,star_mul]
        ac_rfl


/-! ## Oldest-layer curvature -/

lemma polarizedProjection_eq_sum {n : ℕ} (χ : AddChar (Site 4 n) ℂ) (μ : Fin 4)
    (A : Link 4 n → ℂ) :
    polarizedProjection χ μ A = ∑ x : Site 4 n, star (χ x) * A (x,μ) := by
  unfold polarizedProjection dotProduct
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single μ]
  · simp [polarizedWave,linkMode]
  · intro ν _ hν
    simp [polarizedWave,linkMode,hν]
  · simp

/-- Counting-measure Fourier pairing of a curvature component. -/
def curvatureProjection {n : ℕ} (χ : AddChar (Site 4 n) ℂ) (axis transverse : Fin 4)
    (A : Link 4 n → ℂ) : ℂ :=
  ∑ x : Site 4 n, star (χ x) *
    MaxwellAveragedBackground.curlAt (fun _ => 1) A x axis transverse

private lemma curl_shift_sum {n : ℕ} (χ : AddChar (Site 4 n) ℂ) (f : Site 4 n → ℂ)
    (i : Fin 4) :
    (∑ x : Site 4 n, star (χ x) * f (x+step i)) =
      χ (step i) * ∑ x : Site 4 n, star (χ x) * f x := by
  rw [mul_sum]
  calc
    _ = ∑ x : Site 4 n, χ (step i) * (star (χ (x+step i))*f (x+step i)) := by
      apply sum_congr rfl
      intro x _
      have hs : χ (step i) * star (χ (step i)) = 1 := by
        simp only [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,
          AddChar.norm_apply,one_pow,Complex.ofReal_one]
      rw [AddChar.map_add_eq_mul,star_mul]
      calc
        _ = (χ (step i)*star (χ (step i)))*(star (χ x)*f (x+step i)) := by rw [hs,one_mul]
        _ = _ := by ac_rfl
    _ = _ := by
      let e : Site 4 n ≃ Site 4 n := Equiv.addRight (step i : Site 4 n)
      exact Equiv.sum_comp e (fun x : Site 4 n => χ (step i) * (star (χ x) * f x))

theorem curvatureProjection_axial {n : ℕ} (χ : AddChar (Site 4 n) ℂ)
    (axis μ : Fin 4) (hμ : χ (step μ) = 1) (A : Link 4 n → ℂ) :
    curvatureProjection χ axis μ A =
      (χ (step axis)-1)*polarizedProjection χ μ A := by
  simp only [curvatureProjection,MaxwellAveragedBackground.curlAt,one_mul,mul_add,mul_sub,
    sum_add_distrib,sum_sub_distrib]
  rw [curl_shift_sum χ (fun x=>A (x,μ)) axis,curl_shift_sum χ (fun x=>A (x,axis)) μ,
    hμ,one_mul,polarizedProjection_eq_sum]
  ring

theorem norm_curvatureProjection_le {n : ℕ} (χ : AddChar (Site 4 n) ℂ)
    (axis μ : Fin 4) (A : Link 4 n → ℂ) :
    ‖curvatureProjection χ axis μ A‖ ≤
      ∑ x : Site 4 n, ‖MaxwellAveragedBackground.curlAt (fun _=>1) A x axis μ‖ := by
  unfold curvatureProjection
  refine (norm_sum_le _ _).trans_eq ?_
  simp only [norm_mul,norm_star,AddChar.norm_apply,one_mul]

private lemma identityHistory_posDef (n j : ℕ) :
    (historyPrecision n j 4 (fun _ _ => 1)
      (maxwellPrecision (scaleIndex n (j+1)) (fun _ => 1))).PosDef := by
  have h := gramMatrix_eq_historyPrecision (by norm_num : (0:ℝ)≤4) n j (fun _ _ => 1)
  simp only [one_pow] at h
  rw [←h]
  exact gramMatrix_posDef (by norm_num : (0:ℝ)<4) n j (fun _ _ => 1) (by intros; simp)

/-- Oldest field of the actual stationary Maxwell history at width four.
The retained current field is unchanged. -/
def maxwellHistoryLift (n j : ℕ) (v : Link 4 n → ℂ) :
    Link 4 (scaleIndex n (j+1)) → ℂ :=
  finestAmplitude n j (stationaryNoise n 4 j
    (maxwellPrecision (scaleIndex n (j+1)) (fun _=>1)) v)

private lemma norm_positive_inverse {D : ℂ} (hD : 0 < D) :
    ‖(↑(D⁻¹).re : ℂ)‖ = D.re⁻¹ := by
  have hc : D = (D.re : ℂ) := by
    apply Complex.ext
    · rfl
    · exact (Complex.le_def.mp hD.le).2.symm
  have hr : 0 < D.re := (Complex.lt_def.mp hD).1
  conv_lhs => rw [hc,←Complex.ofReal_inv,Complex.ofReal_re,Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]

/-- A nonzero current axial curvature mode has a large oldest-layer
counting-sum response. The bound uses the actual full stationary history and
a constant chosen before depth and volume. -/
theorem maxwellHistoryLift_curvature_lower (n j : ℕ)
    (ψ : AddChar (Site 4 n) ℂ) (hψ : ψ ≠ 1) (axis μ : Fin 4) (hμ : μ ≠ axis)
    (haxial : ∀ ν, ν ≠ axis → ψ (step ν) = 1) (v : Link 4 n → ℂ) :
    ((4:ℝ)^(j+1)/33) * ‖curvatureProjection ψ axis μ v‖ ≤
      ∑ x : Site 4 (scaleIndex n (j+1)),
        ‖MaxwellAveragedBackground.curlAt (fun _=>1) (maxwellHistoryLift n j v) x axis μ‖ := by
  let u : ℕ → Fin 4 → ℂ := fun _ _ => 1
  let χ := principalChar n u (j+1) ψ
  let L := modeLaplacian (fun _=>1) χ
  let D := diagonalFlow n 4 u j (barePropagator (fun _=>1)) ψ μ
  let q := longRawSymbol n u (j+1) χ μ
  let A := maxwellHistoryLift n j v
  have hχ : longRestrictChar n (j+1) χ = ψ :=
    principalChar_longRestrict n u (j+1) ψ
  have htrans (ν : Fin 4) (hν : ν ≠ axis) : χ (step ν) = 1 :=
    principalChar_step_eq_one n ψ ν (haxial ν hν) (j+1)
  have hχ' : χ ≠ 1 := by
    intro ht
    apply hψ
    rw [←hχ,ht,longRestrictChar_one]
  have hL : 0 < L := modeLaplacian_pos _ χ (modeGradient_one_nonzero χ hχ')
  have hLreal : 0 < L.re := (Complex.lt_def.mp hL).1
  have hbase : multiplier (scaleIndex n (j+1)) (referencePrecisionFamily referenceBarePropagator) =
      maxwellPrecision (scaleIndex n (j+1)) (fun _=>1) := by
    rw [referencePrecisionFamily_bare,←maxwellPrecision_eq_multiplier]
  have hH := identityHistory_posDef n j
  rw [←hbase] at hH
  have hA : (multiplier (scaleIndex n (j+1))
        (referencePrecisionFamily referenceBarePropagator)).IsHermitian := by
    rw [hbase]
    exact Matrix.isHermitian_conjTranspose_mul_self _
  have h := stationaryNoise_polarizedProjection n 4 (by norm_num) j
    referenceBarePropagator referenceBarePropagator_pos hA hH χ (hχ ▸ hψ) μ (htrans μ hμ) v
  rw [hbase,hχ,diagonalFlow_referenceBare n j 4 ψ hψ μ,
    referenceBarePropagator,ite_eq_right hχ',inv_inv] at h
  have hc := longRawSymbol_axial_mul_difference n (j+1) χ axis μ hμ htrans
  rw [hχ] at hc
  have hq : ‖q‖ * ‖χ (step axis)-1‖ = ‖ψ (step axis)-1‖ := by
    rw [←norm_mul]
    exact congrArg norm hc
  have hD : 0 < D := by
    dsimp only [D,u]
    rw [←diagonalFlow_referenceBare n j 4 ψ hψ μ]
    exact diagonalFlow_pos n (by norm_num) _ j _ referenceBarePropagator_pos ψ μ
  have hDr : 0 < D.re := (Complex.lt_def.mp hD).1
  have he : L.re * ‖polarizedProjection χ μ A‖ = ‖q‖ * D.re⁻¹ * ‖polarizedProjection ψ μ v‖ := by
    have hh := congrArg norm h
    change ‖(↑L.re:ℂ) * polarizedProjection χ μ A‖ =
      ‖star q * (↑(D⁻¹).re:ℂ) * polarizedProjection ψ μ v‖ at hh
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hLreal.le,norm_mul,norm_mul,norm_star,
      norm_positive_inverse hD] at hh
    exact hh
  have habs : L.re*D.re * ‖curvatureProjection χ axis μ A‖ =
      ‖curvatureProjection ψ axis μ v‖ := by
    rw [curvatureProjection_axial χ axis μ (htrans μ hμ),
      curvatureProjection_axial ψ axis μ (haxial μ hμ),norm_mul,norm_mul,←hq]
    calc
      _ = D.re * ‖χ (step axis)-1‖ * (L.re*‖polarizedProjection χ μ A‖) := by ring
      _ = _ := by rw [he]; field_simp
  have hl : (4:ℝ)^(j+1) * L.re = scaledLaplacian n u (j+1) ψ := by
    have ht := congrArg Complex.re (scaledLaplacian_eq n (j+1) u ψ)
    simp only [u,one_pow] at ht
    change (scaledLaplacian n u (j+1) ψ : ℂ).re =
      ((4:ℂ)^(j+1) * L).re at ht
    calc
      _ = (Complex.ofReal ((4:ℝ)^(j+1))*L).re := (Complex.re_ofReal_mul _ _).symm
      _ = ((4:ℂ)^(j+1)*L).re := by push_cast; rfl
      _ = _ := ht.symm
  have hh := principal_scalar_cost_le n j ψ μ
  change scaledLaplacian n u (j+1) ψ * D.re ≤ 33 at hh
  have hb : (4:ℝ)^(j+1) * ‖curvatureProjection ψ axis μ v‖ ≤
      33*‖curvatureProjection χ axis μ A‖ := by
    rw [←habs]
    calc
      _ = (scaledLaplacian n u (j+1) ψ * D.re)*‖curvatureProjection χ axis μ A‖ := by rw [←hl]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hh (norm_nonneg _)
  have hf : ((4:ℝ)^(j+1)/33) * ‖curvatureProjection ψ axis μ v‖ ≤
      ‖curvatureProjection χ axis μ A‖ := by
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ (by norm_num)).mpr (by linarith)
  exact hf.trans (norm_curvatureProjection_le χ axis μ A)


/-! ## The current elementary source rows -/

open WilsonBlockGauge (IsTree)
open SU2WilsonAveragedCartanJets (extendFree_tree)
open SU2FlatGaussianSchur
open SU2WilsonAveragedConditionalLocality
open WilsonGaussianSources
open Mettapedia.ProbabilityTheory.GaussianQuadraticMoments

private lemma topPrecision_upper (n : ℕ) :
    ∀ j (A : Matrix (Link 4 (scaleIndex n (j+1))) (Link 4 (scaleIndex n (j+1))) ℂ),
      (historyPrecision n j 4 (fun _ _ => 1) A).PosDef →
      ∀ v : Link 4 n → ℂ,
        quadratic (generatedPrecision n 4 (fun _ _ => 1) j A) v ≤
          4*MaxwellAveragedBackgroundSoft.mass v := by
  intro j
  induction j with
  | zero =>
    intro A hH v
    simp only [historyPrecision_zero,one_pow] at hH
    have h := SU2FlatGaussianSchur.conditional_cost_lower n 4 (fun _=>1) A hH v 0
    have hb : MaxwellAveragedBackground.block (n:=n) (fun _=>1) 0 = 0 := by
      funext l
      simp [MaxwellAveragedBackground.block]
    rw [map_zero,hb,sub_zero] at h
    simpa only [generatedPrecision,one_pow,quadratic,Matrix.mulVec_zero,
      dotProduct_zero,Complex.zero_re,zero_add] using h
  | succ j ih =>
    intro A hH v
    have h := historyPrecision_eliminated_posDef n j 4 (fun _ _=>1) A hH
    simpa only [generatedPrecision] using ih _ h v

private lemma extendL_mass (n : ℕ) (z : RootIndex n → ℂ) :
    MaxwellAveragedBackgroundSoft.mass (extendL n z) = ∑ i,‖z i‖^2 := by
  let f := fun e => (↑(‖extendL n z e‖^2 : ℝ) : ℂ)
  have hf : ∀ e, IsTree e → f e = 0 := by
    intro e he
    simp only [f,extendL_apply,extendFree_tree n z e he,norm_zero,
      zero_pow (by decide : (2:ℕ)≠0),Complex.ofReal_zero]
  have h := congrArg Complex.re (sum_over_free n f hf)
  simpa only [Complex.re_sum,f,Complex.ofReal_re,extendL_apply,extendFree_freeEdge,
    MaxwellAveragedBackgroundSoft.mass] using h

/-- A depth- and volume-independent upper precision in the actual next
rooted conditional. The older trial sends all integrated fields to zero.
The added soft block costs at most one times the current counting mass. -/
theorem generatedConditional_identity_upper (n j : ℕ) (z : RootIndex n → ℂ) :
    quadratic (generatedConditional n j 4 (fun _ _ => 1)) z ≤ 5*∑ i,‖z i‖^2 := by
  rw [conditional_identity,conditionalPrecision_quadratic]
  have h₁ := topPrecision_upper (doubleIndex n) j _ (identityHistory_posDef _ j) (extendL n z)
  have h₂ := MaxwellAveragedBackgroundSoft.mass_block_le (fun _=>1) (fun _=>norm_one) (extendL n z)
  rw [extendL_mass] at h₁ h₂
  change quadratic (kineticPrecision (doubleIndex n) j) (extendL n z) ≤ _ at h₁
  linarith only [h₁,h₂]

private lemma inverse_quadratic_lower_of_direction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (hH : H.PosDef) (g : ι → ℂ)
    {C : ℝ} (hC : 0 < C) (h : quadratic H g ≤ C*∑ i,‖g i‖^2) :
    (∑ i,‖g i‖^2)/C ≤ quadratic H⁻¹ g := by
  let y := H⁻¹ *ᵥ g
  have hy : H *ᵥ y = g := inverse_mulVec H hH g
  have hyq : quadratic H y = quadratic H⁻¹ g := by
    simp only [quadratic,hy,y,real_dot_symm]
  have hpos : 0 ≤ quadratic H (((C⁻¹:ℝ):ℂ) • g - y) :=
    (Complex.le_def.mp (hH.posSemidef.dotProduct_mulVec_nonneg _)).1
  rw [quadratic_sub H hH.isHermitian,quadratic_real_smul,hyq,hy,
    star_smul,smul_dotProduct,smul_eq_mul,←normSum_eq_dot] at hpos
  simp only [Complex.star_def,Complex.conj_ofReal,←Complex.ofReal_mul,Complex.ofReal_re] at hpos
  have hh := mul_le_mul_of_nonneg_left h (sq_nonneg C⁻¹)
  have hi : (C⁻¹)^2*(C*∑ i,‖g i‖^2) = C⁻¹*∑ i,‖g i‖^2 := by field_simp
  rw [hi] at hh
  rw [div_eq_mul_inv,mul_comm _ C⁻¹]
  linarith only [hpos,hh]

/-- The oldest-layer response to a current linear mark, at unit inverse
quadratic temperature. The full covariance has an additional factor of
one over the physical inverse temperature. -/
def historyResponse (n j : ℕ) (g : RootIndex n → ℂ) :
    Link 4 (scaleIndex (doubleIndex n) (j+1)) → ℂ :=
  maxwellHistoryLift (doubleIndex n) j
    (extendL n ((generatedConditional n j 4 (fun _ _=>1))⁻¹ *ᵥ g))

/-- Root-coordinate column of an axial curvature pairing. -/
def curvatureLoad {n : ℕ} (ψ : AddChar (Site 4 (doubleIndex n)) ℂ)
    (axis μ : Fin 4) : RootIndex n → ℂ :=
  (extendMatrix n).conjTranspose *ᵥ (star (ψ (step axis)-1) • polarizedWave ψ μ)

private lemma curvatureLoad_pairing {n : ℕ} (ψ : AddChar (Site 4 (doubleIndex n)) ℂ)
    (axis μ : Fin 4) (hμ : ψ (step μ)=1) (z : RootIndex n → ℂ) :
    curvatureProjection ψ axis μ (extendL n z) = star (curvatureLoad ψ axis μ) ⬝ᵥ z := by
  rw [curvatureLoad,adjoint_dot,Matrix.conjTranspose_conjTranspose,extendMatrix_mulVec,
    star_smul,star_star,smul_dotProduct,smul_eq_mul,curvatureProjection_axial ψ axis μ hμ,
    polarizedProjection]

/-- For the current axial curvature mark, the induced oldest curvature
counting-sum has a lower bound growing as four to the number of older steps.
The coefficient depends only on the fixed current mark and geometry. -/
theorem curvatureLoad_historyResponse_lower (n j : ℕ)
    (ψ : AddChar (Site 4 (doubleIndex n)) ℂ) (hψ : ψ ≠ 1) (axis μ : Fin 4) (hμ : μ ≠ axis)
    (haxial : ∀ ν, ν ≠ axis → ψ (step ν) = 1) :
    ((4:ℝ)^(j+1)/165) * (∑ i,‖curvatureLoad ψ axis μ i‖^2) ≤
      ∑ x : Site 4 (scaleIndex (doubleIndex n) (j+1)),
        ‖MaxwellAveragedBackground.curlAt (fun _=>1)
          (historyResponse n j (curvatureLoad ψ axis μ)) x axis μ‖ := by
  let H := generatedConditional n j 4 (fun _ _=>1)
  let g := curvatureLoad ψ axis μ
  let z := H⁻¹ *ᵥ g
  have hH : H.PosDef :=
    generatedConditional_posDef (by norm_num) n j (fun _ _=>1) (by intros; simp)
  have h := inverse_quadratic_lower_of_direction H hH g (by norm_num)
    (generatedConditional_identity_upper n j g)
  have hp : (∑ i,‖g i‖^2)/5 ≤ ‖curvatureProjection ψ axis μ (extendL n z)‖ := by
    rw [curvatureLoad_pairing ψ axis μ (haxial μ hμ)]
    exact h.trans (Complex.re_le_norm _)
  have hl := maxwellHistoryLift_curvature_lower (doubleIndex n) j ψ hψ axis μ hμ haxial (extendL n z)
  calc
    _ = ((4:ℝ)^(j+1)/33) * ((∑ i,‖g i‖^2)/5) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hp (by positivity)).trans hl


private def stationaryRootL (n : ℕ) (α : ℝ)
    (A : Matrix (Link 4 (doubleIndex n)) (Link 4 (doubleIndex n)) ℂ) :
    (Link 4 n → ℂ) →ₗ[ℂ] (RootIndex n → ℂ) :=
  (Matrix.toLin' ((conditionalPrecision n α (fun _=>1) A)⁻¹)).comp
    ((α:ℂ) • Matrix.toLin' (rootBlockMatrix n (fun _=>1)).conjTranspose)

private def stationaryNoiseL (n : ℕ) (α : ℝ) :
    (j : ℕ) → Matrix (Link 4 (scaleIndex n (j+1))) (Link 4 (scaleIndex n (j+1))) ℂ →
      (Link 4 n → ℂ) →ₗ[ℂ] (NoiseIndex n j → ℂ)
  | 0,A => stationaryRootL n α A
  | j+1,A =>
    let m := stationaryNoiseL n α j
      (eliminatedPrecision (scaleIndex n (j+1)) α (fun _=>1) A)
    let w := (stationaryRootL (scaleIndex n (j+1)) α A).comp ((finestL n j).comp m)
    LinearMap.pi (Sum.elim (fun i => (LinearMap.proj i).comp m) (fun i => (LinearMap.proj i).comp w))

private lemma stationaryNoiseL_apply (n : ℕ) (α : ℝ) :
    ∀ j (A : Matrix (Link 4 (scaleIndex n (j+1))) (Link 4 (scaleIndex n (j+1))) ℂ)
        (v : Link 4 n → ℂ), stationaryNoiseL n α j A v = stationaryNoise n α j A v := by
  intro j
  induction j with
  | zero => intro A v; rfl
  | succ j ih =>
    intro A v
    let K := eliminatedPrecision (scaleIndex n (j+1)) α (fun _=>1) A
    funext i
    cases i with
    | inl i => exact congrFun (ih K v) i
    | inr i =>
      change stationaryRoot (scaleIndex n (j+1)) α (fun _=>1) A
          (finestL n j (stationaryNoiseL n α j K v)) i =
        stationaryRoot (scaleIndex n (j+1)) α (fun _=>1) A
          (finestAmplitude n j (stationaryNoise n α j K v)) i
      rw [ih K v,finestL_apply]

/-- Linearity of the current source response with every earlier Schur
minimizer included. -/
def historyResponseL (n j : ℕ) :
    (RootIndex n → ℂ) →ₗ[ℂ] (Link 4 (scaleIndex (doubleIndex n) (j+1)) → ℂ) :=
  let m := stationaryNoiseL (doubleIndex n) 4 j
    (maxwellPrecision (scaleIndex (doubleIndex n) (j+1)) (fun _=>1))
  (finestL (doubleIndex n) j).comp
    (m.comp ((extendL n).comp (Matrix.toLin' (generatedConditional n j 4 (fun _ _=>1))⁻¹)))

lemma historyResponseL_apply (n j : ℕ) (g : RootIndex n → ℂ) :
    historyResponseL n j g = historyResponse n j g := by
  unfold historyResponseL historyResponse maxwellHistoryLift
  simp only [LinearMap.comp_apply,Matrix.toLin'_apply,finestL_apply,stationaryNoiseL_apply]

open WilsonKineticReference (wilsonReserve wilsonReserve_pos)
open scoped Matrix

/-- The current plaquette sources in a fixed orientation. -/
def orientedPlaquettes (n : ℕ) (plane : Plane 4) : Finset (Plaquette 4 (doubleIndex n)) :=
  Finset.univ.image (fun x => (x,plane))

private lemma orientedPlaquettes_mem (n : ℕ) (plane : Plane 4)
    (x : Site 4 (doubleIndex n)) : (x,plane) ∈ orientedPlaquettes n plane :=
  mem_image.mpr ⟨x,mem_univ _,rfl⟩

/-- The actual elementary curvature column of the existing source matrix.
The Wilson reserve normalization is part of the column. -/
def elementaryCurvatureLoad (n j : ℕ) (plane : Plane 4)
    (x : Site 4 (doubleIndex n)) : RootIndex n → ℂ :=
  (rootSource j (orientedPlaquettes n plane)).conjTranspose *ᵥ
    Pi.single (⟨(x,plane),orientedPlaquettes_mem n plane x⟩, (0:Fin 3)) (1:ℂ)

lemma elementaryCurvatureLoad_pairing (n j : ℕ) (plane : Plane 4)
    (x : Site 4 (doubleIndex n)) (z : RootIndex n → ℂ) :
    star (elementaryCurvatureLoad n j plane x) ⬝ᵥ z =
      (Real.sqrt wilsonReserve:ℂ) *
        MaxwellAveragedBackground.curlAt (fun _=>1) (extendL n z) x plane.val.1 plane.val.2 := by
  rw [elementaryCurvatureLoad,adjoint_dot,Matrix.conjTranspose_conjTranspose]
  let i : (orientedPlaquettes n plane) × Fin 3 := (⟨(x,plane),orientedPlaquettes_mem n plane x⟩,0)
  let e : (orientedPlaquettes n plane) × Fin 3 → ℂ := Pi.single i 1
  have hi : star e = e := by
    funext b
    by_cases h : b=i
    · subst b
      simp [e,Pi.star_apply]
    · simp [e,Pi.star_apply,h]
  change star e ⬝ᵥ _ = _
  rw [hi]
  dsimp only [e]
  rw [single_dotProduct,one_mul,rootSource_mulVec,selectedMatrix_mulVec,sourceRow,ite_eq_left rfl,
    LinearMap.smul_apply,smul_eq_mul,curvatureRow_apply]
  unfold MaxwellAveragedBackground.curlAt WilsonMaxwellBlock.curl WilsonMaxwellBlock.curlAt
  simp only [one_mul]
  ring

private lemma axialLoad_eq_source_sum (n j : ℕ) (plane : Plane 4)
    (ψ : AddChar (Site 4 (doubleIndex n)) ℂ) (hψ : ψ (step plane.val.2)=1) :
    (Real.sqrt wilsonReserve:ℂ) • curvatureLoad ψ plane.val.1 plane.val.2 =
      ∑ x : Site 4 (doubleIndex n), (ψ x) • elementaryCurvatureLoad n j plane x := by
  let g := curvatureLoad ψ plane.val.1 plane.val.2
  let R := (Real.sqrt wilsonReserve:ℂ)
  let q := fun x => elementaryCurvatureLoad n j plane x
  have h (z : RootIndex n → ℂ) :
      star (R • g) ⬝ᵥ z = star (∑ x : Site 4 (doubleIndex n),ψ x • q x) ⬝ᵥ z := by
    rw [star_smul,smul_dotProduct,smul_eq_mul,show star R=R by exact Complex.conj_ofReal _,
      ←curvatureLoad_pairing ψ plane.val.1 plane.val.2 hψ,curvatureProjection,star_sum,
      sum_dotProduct,mul_sum]
    simp only [star_smul,smul_dotProduct,smul_eq_mul,q,elementaryCurvatureLoad_pairing]
    apply sum_congr rfl
    intro x _
    dsimp only [R]
    ring
  funext i
  have he := h (Pi.single i (1:ℂ))
  rw [dotProduct_single, dotProduct_single,mul_one,mul_one] at he
  exact star_injective he

private lemma curvatureMass_sum_le {n m : ℕ} (L : (RootIndex n → ℂ) →ₗ[ℂ] (Link 4 m → ℂ))
    (axis μ : Fin 4) (ψ : AddChar (Site 4 (doubleIndex n)) ℂ)
    (g : Site 4 (doubleIndex n) → RootIndex n → ℂ) :
    (∑ x : Site 4 m, ‖MaxwellAveragedBackground.curlAt (fun _=>1)
      (L (∑ y : Site 4 (doubleIndex n), ψ y • g y)) x axis μ‖) ≤
      ∑ y : Site 4 (doubleIndex n), ∑ x : Site 4 m,
        ‖MaxwellAveragedBackground.curlAt (fun _=>1) (L (g y)) x axis μ‖ := by
  have hl (x : Site 4 m) : MaxwellAveragedBackground.curlAt (fun _=>1)
      (L (∑ y : Site 4 (doubleIndex n),ψ y • g y)) x axis μ =
      ∑ y : Site 4 (doubleIndex n),ψ y*
        MaxwellAveragedBackground.curlAt (fun _=>1) (L (g y)) x axis μ := by
    rw [map_sum]
    simp only [map_smul,MaxwellAveragedBackground.curlAt,Finset.sum_apply,Pi.smul_apply,
      smul_eq_mul,one_mul,←sum_add_distrib,←sum_sub_distrib]
    apply sum_congr rfl
    intro y _
    ring
  simp_rw [hl]
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  refine (norm_sum_le _ _).trans_eq ?_
  simp only [norm_mul,AddChar.norm_apply,one_mul]


private lemma curvatureMass_smul {n : ℕ} (c : ℝ) (hc : 0≤c) (A : Link 4 n → ℂ)
    (axis μ : Fin 4) :
    (∑ x : Site 4 n, ‖MaxwellAveragedBackground.curlAt (fun _=>1) ((c:ℂ) • A) x axis μ‖) =
      c * ∑ x : Site 4 n, ‖MaxwellAveragedBackground.curlAt (fun _=>1) A x axis μ‖ := by
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  have h : MaxwellAveragedBackground.curlAt (fun _=>1) ((c:ℂ) • A) x axis μ =
      (c:ℂ)* MaxwellAveragedBackground.curlAt (fun _=>1) A x axis μ := by
    simp only [MaxwellAveragedBackground.curlAt,Pi.smul_apply,smul_eq_mul,one_mul]
    ring
  rw [h,norm_mul,Complex.norm_real,Real.norm_of_nonneg hc]

/-- A growth coefficient for an elementary mark, with the current geometry
and character fixed before the history depth. -/
def elementaryGrowthRate (n : ℕ) (plane : Plane 4) (ψ : AddChar (Site 4 (doubleIndex n)) ℂ) : ℝ :=
  Real.sqrt wilsonReserve * (∑ i,‖curvatureLoad ψ plane.val.1 plane.val.2 i‖^2) /
    (165 * Fintype.card (Site 4 (doubleIndex n)))

private lemma curvatureLoad_nonzero {n : ℕ}
    (ψ : AddChar (Site 4 (doubleIndex n)) ℂ) (axis μ : Fin 4)
    (hax : ψ (step axis) ≠ 1) : curvatureLoad ψ axis μ ≠ 0 := by
  intro hz
  let i : RootIndex n := Sum.inl ((0 : Site 4 n),μ)
  have hi : (freeEdge n i).2=μ := rfl
  have he := congrFun hz i
  rw [curvatureLoad,extendMatrix_adjoint] at he
  change star (ψ (step axis)-1) * (ψ (freeEdge n i).1 *
    (Pi.single μ 1 : Fin 4 → ℂ) (freeEdge n i).2) = 0 at he
  rw [hi,Pi.single_eq_same,mul_one] at he
  have ha : star (ψ (step axis)-1) ≠ 0 := by
    exact star_ne_zero.mpr (sub_ne_zero.mpr hax)
  have hb : ψ (freeEdge n i).1 ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [AddChar.norm_apply]
    exact one_ne_zero
  exact mul_ne_zero ha hb he

theorem elementaryGrowthRate_pos (n : ℕ) (plane : Plane 4)
    (ψ : AddChar (Site 4 (doubleIndex n)) ℂ) (hψ : ψ (step plane.val.1) ≠ 1) :
    0 < elementaryGrowthRate n plane ψ := by
  have hg := curvatureLoad_nonzero ψ plane.val.1 plane.val.2 hψ
  have hne : ∃ i, curvatureLoad ψ plane.val.1 plane.val.2 i ≠ 0 := by
    by_contra! h
    exact hg (funext h)
  rcases hne with ⟨i,hi⟩
  have hp : 0 < ∑ i, ‖curvatureLoad ψ plane.val.1 plane.val.2 i‖^2 :=
    sum_pos' (fun _ _=>sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_pos (norm_pos_iff.mpr hi)⟩
  unfold elementaryGrowthRate
  exact div_pos (mul_pos (Real.sqrt_pos_of_pos wilsonReserve_pos) hp)
    (by positivity)

/-- At every depth some elementary source row from the fixed current
orientation has oldest-layer absolute curvature at least a constant times
four to the number of older eliminations. -/
theorem exists_elementaryCurvatureLoad_historyResponse_lower (n : ℕ) (plane : Plane 4)
    (ψ : AddChar (Site 4 (doubleIndex n)) ℂ) (hψ : ψ ≠ 1)
    (haxial : ∀ ν, ν ≠ plane.val.1 → ψ (step ν)=1) (j : ℕ) :
    ∃ x : Site 4 (doubleIndex n),
      elementaryGrowthRate n plane ψ * (4:ℝ)^(j+1) ≤
        ∑ y : Site 4 (scaleIndex (doubleIndex n) (j+1)),
          ‖MaxwellAveragedBackground.curlAt (fun _=>1)
            (historyResponse n j (elementaryCurvatureLoad n j plane x)) y plane.val.1 plane.val.2‖ := by
  have hμ : plane.val.2 ≠ plane.val.1 := ne_of_gt plane.property
  let A := fun x : Site 4 (doubleIndex n) => elementaryCurvatureLoad n j plane x
  let g := curvatureLoad ψ plane.val.1 plane.val.2
  let r := Real.sqrt wilsonReserve
  let L := historyResponseL n j
  let m := scaleIndex (doubleIndex n) (j+1)
  let f := fun x : Site 4 (doubleIndex n) => ∑ y : Site 4 m,
    ‖MaxwellAveragedBackground.curlAt (fun _=>1) (L (A x)) y plane.val.1 plane.val.2‖
  have hsum := curvatureMass_sum_le L plane.val.1 plane.val.2 ψ A
  have hload : (r:ℂ) • g = ∑ x : Site 4 (doubleIndex n), ψ x • A x :=
    axialLoad_eq_source_sum n j plane ψ (haxial _ hμ)
  rw [←hload,map_smul,curvatureMass_smul r (Real.sqrt_nonneg _)] at hsum
  have hl := curvatureLoad_historyResponse_lower n j ψ hψ plane.val.1 plane.val.2 hμ haxial
  have he : r * (((4:ℝ)^(j+1)/165) * ∑ i,‖g i‖^2) ≤ ∑ x, f x := by
    have h := mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg wilsonReserve)
    rw [←historyResponseL_apply] at h
    exact h.trans hsum
  let C := elementaryGrowthRate n plane ψ *(4:ℝ)^(j+1)
  have he' : (Fintype.card (Site 4 (doubleIndex n)):ℝ)*C ≤ ∑ x, f x := by
    have hcard : (Fintype.card (Site 4 (doubleIndex n)):ℝ)≠0 := by positivity
    convert he using 1
    dsimp only [C,elementaryGrowthRate,r,g]
    field_simp
  have hc : ∃ x, C ≤ f x := by
    by_contra! h
    have hlt : (∑ x, f x) < ∑ _x : Site 4 (doubleIndex n), C := by
      apply sum_lt_sum (fun i _=>(h i).le)
      exact ⟨0,mem_univ _,h 0⟩
    simp only [sum_const,card_univ,nsmul_eq_mul] at hlt
    exact (not_lt_of_ge he') hlt
  obtain ⟨x,hx⟩ := hc
  refine ⟨x,?_⟩
  simpa only [C,f,A,L,m,historyResponseL_apply] using hx

open WilsonCurvatureFactorization (plane01)

private def sideSixAxial : AddChar (Site 4 (doubleIndex 0)) ℂ :=
  momentumChar (doubleIndex 0) (Pi.single 0 1)

private lemma sideSixAxial_off (ν : Fin 4) (hν : ν ≠ 0) :
    sideSixAxial (step ν) = 1 := by
  rw [sideSixAxial,momentumChar_step,Pi.single_apply,ite_eq_right hν,AddChar.zmod_zero]
  rfl

private lemma sideSixAxial_ne : sideSixAxial ≠ 1 := by
  intro h
  let a : Site 4 (doubleIndex 0) := Pi.single 0 1
  have h' : momentumChar (doubleIndex 0) a = momentumChar (doubleIndex 0) 0 :=
    h.trans (momentumChar_zero_eq_one (doubleIndex 0)).symm
  have he : a = 0 := momentumChar_injective (doubleIndex 0) h'
  have hz := congrFun he (0:Fin 4)
  have hne : (1 : ZMod (doubleIndex 0+3)) ≠ 0 := by
    change (1 : ZMod 6) ≠ 0
    decide
  exact hne (by simpa only [a,Pi.single_eq_same,Pi.zero_apply] using hz)

private lemma sideSixAxial_at : sideSixAxial (step (0:Fin 4)) ≠ 1 := by
  intro h
  apply sideSixAxial_ne
  apply char_ext_steps
  intro ν
  change sideSixAxial (step ν) = 1
  by_cases hν : ν=0
  · simpa only [hν] using h
  · exact sideSixAxial_off ν hν

attribute [local irreducible] elementaryGrowthRate sideSixAxial in
/-- A fixed side-six current torus and side-three parent suffice to rule out
a depth-uniform oldest-layer counting-mass bound for the elementary Gaussian
source columns. The lower bound concerns gauge-invariant curvature. -/
theorem exists_fixed_geometry_elementary_response_growth :
    ∃ C : ℝ, 0<C ∧ ∀ j, ∃ x : Site 4 (doubleIndex 0),
      C*(4:ℝ)^(j+1) ≤
        ∑ y : Site 4 (scaleIndex (doubleIndex 0) (j+1)),
          ‖MaxwellAveragedBackground.curlAt (fun _=>1)
            (historyResponse 0 j (elementaryCurvatureLoad 0 j plane01 x)) y 0 1‖ := by
  refine ⟨elementaryGrowthRate 0 plane01 sideSixAxial,
    elementaryGrowthRate_pos 0 plane01 sideSixAxial sideSixAxial_at,?_⟩
  intro j
  exact exists_elementaryCurvatureLoad_historyResponse_lower 0 plane01 sideSixAxial
    sideSixAxial_ne sideSixAxial_off j


/-! ## Kinetic cost and reality of the same responses -/

open Mettapedia.ProbabilityTheory.GaussianQuadraticSources

/-- The curvature load can make the oldest curvature counting norm large
while the cost of the same shift in the matched kinetic form is at most one. -/
theorem elementaryCurvatureLoad_inverse_cost_le (n j : ℕ) (plane : Plane 4)
    (x : Site 4 (doubleIndex n)) :
    quadratic (generatedConditional n j 4 (fun _ _=>1))⁻¹
      (elementaryCurvatureLoad n j plane x) ≤ 1 := by
  let T := orientedPlaquettes n plane
  let H := generatedConditional n j 4 (fun _ _=>1)
  let C := rootSource j T
  let i : T × Fin 3 := (⟨(x,plane),orientedPlaquettes_mem n plane x⟩,0)
  let e : T × Fin 3 → ℂ := Pi.single i 1
  have hH : H.PosDef :=
    generatedConditional_posDef (by norm_num) n j (fun _ _=>1) (by intros; simp)
  have hC (a : RootIndex n → ℂ) : 1*(∑ r, ‖(C *ᵥ a) r‖^2)≤quadratic H a :=
    by simpa only [one_mul] using rootSource_domination n j T a
  have h := sourceCovariance_upper H C hH (by norm_num : (0:ℝ)<1) hC e
  rw [sourceCovariance_quadratic] at h
  have he : (∑ r,‖e r‖^2)=1 := by
    rw [Finset.sum_eq_single i]
    · simp [e]
    · intro r _ hr
      simp [e,hr]
    · simp
  rw [he,div_one] at h
  exact h

private lemma extendL_im_zero (n : ℕ) (a : RootIndex n → ℂ) (ha : ∀ i,(a i).im=0) :
    ∀ e, (extendL n a e).im=0 := by
  have h : a = realEmbed (fun i=>(a i).re) := by
    funext i
    apply Complex.ext
    · rfl
    · exact ha i
  intro e
  rw [h,extendL_realEmbed]
  rfl

private lemma stationaryRoot_im_zero (n : ℕ) (α : ℝ)
    (A : Matrix (Link 4 (doubleIndex n)) (Link 4 (doubleIndex n)) ℂ)
    (hA : ∀ e f,(A e f).im=0) (v : Link 4 n → ℂ) (hv : ∀ e,(v e).im=0) :
    ∀ i,(stationaryRoot n α (fun _=>1) A v i).im=0 := by
  let Q := rootBlockMatrix n (fun _=>1)
  let H := conditionalPrecision n α (fun _=>1) A
  have hq := mulVec_im_zero Q.conjTranspose
    (real_entries_conjTranspose Q (rootBlockMatrix_one_real n)) v hv
  have hf : ∀ i,(((α:ℂ) • (Q.conjTranspose *ᵥ v)) i).im=0 := by
    intro i
    simp only [Pi.smul_apply,smul_eq_mul,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,hq,mul_zero,zero_mul,add_zero]
  exact mulVec_im_zero _ (real_entries_inv H (conditionalPrecision_one_real n α A hA)) _ hf

private lemma finestAmplitude_im_zero (n j : ℕ) (a : NoiseIndex n j→ℂ)
    (ha : ∀ i,(a i).im=0) : ∀ e,(finestAmplitude n j a e).im=0 := by
  cases j with
  | zero => exact extendL_im_zero n a ha
  | succ j => exact extendL_im_zero (scaleIndex n (j+1)) (fun i=>a (.inr i)) (fun i=>ha (.inr i))

private lemma stationaryNoise_im_zero (n : ℕ) (α : ℝ) :
    ∀ j (A : Matrix (Link 4 (scaleIndex n (j+1))) (Link 4 (scaleIndex n (j+1))) ℂ),
      (∀ e f,(A e f).im=0) → ∀ v : Link 4 n→ℂ, (∀ e,(v e).im=0) →
      ∀ i,(stationaryNoise n α j A v i).im=0 := by
  intro j
  induction j with
  | zero =>
    intro A hA v hv
    exact stationaryRoot_im_zero n α A hA v hv
  | succ j ih =>
    intro A hA v hv i
    let K := eliminatedPrecision (scaleIndex n (j+1)) α (fun _=>1) A
    let a := stationaryNoise n α j K v
    have ha : ∀ i,(a i).im=0 := ih K (eliminatedPrecision_one_real _ α A hA) v hv
    cases i with
    | inl i => exact ha i
    | inr i =>
      exact stationaryRoot_im_zero _ α A hA _
        (finestAmplitude_im_zero n j a ha) i

/-- These elementary columns and their whole-history responses lie in the
real neutral color. Complex Fourier coordinates only compute the test pairing. -/
theorem elementaryCurvatureLoad_historyResponse_real (n j : ℕ) (plane : Plane 4)
    (x : Site 4 (doubleIndex n)) :
    ∀ e,(historyResponse n j (elementaryCurvatureLoad n j plane x) e).im=0 := by
  let T := orientedPlaquettes n plane
  let H := generatedConditional n j 4 (fun _ _=>1)
  let g := elementaryCurvatureLoad n j plane x
  let i : T × Fin 3 := (⟨(x,plane),orientedPlaquettes_mem n plane x⟩,0)
  have hg : ∀ k,(g k).im=0 := by
    have h := mulVec_im_zero (rootSource j T).conjTranspose
      (real_entries_conjTranspose _ (rootSource_real j T)) (realEmbed (Pi.single i 1)) (fun _=>rfl)
    rw [realEmbed_single] at h
    exact h
  let z := H⁻¹ *ᵥ g
  have hz : ∀ i,(z i).im=0 :=
    mulVec_im_zero _ (real_entries_inv H (generatedConditional_identity_real n j)) _ hg
  exact finestAmplitude_im_zero (doubleIndex n) j _
    (stationaryNoise_im_zero (doubleIndex n) 4 j _
      (maxwellPrecision_one_real _) (extendL n z) (extendL_im_zero n z hz))


/-- The function used in the axial calculation attains the full stationary
cost, with the finest action once and all soft penalties. -/
theorem stationaryNoise_historyCost (n : ℕ) (α : ℝ) :
    ∀ j (A : Matrix (Link 4 (scaleIndex n (j+1))) (Link 4 (scaleIndex n (j+1))) ℂ),
      (historyPrecision n j α (fun _ _=>1) A).PosDef → ∀ v : Link 4 n→ℂ,
      SU2WilsonAveragedStiffness.historyCost n j α (fun _ _=>1) A
          (complexHistory n j v (stationaryNoise n α j A v)) =
        quadratic (generatedPrecision n α (fun _ _=>1) j A) v := by
  intro j
  induction j with
  | zero =>
    intro A hH v
    simp only [historyPrecision_zero,one_pow] at hH
    have h := stationaryRoot_cost n α (fun _=>1) A hH v
    simpa only [stationaryNoise,SU2WilsonAveragedStiffness.historyCost,
      complexHistory,MaxwellAveragedBackgroundSoft.finest,MaxwellAveragedBackgroundSoft.penalty,
      MaxwellAveragedBackgroundSoft.mismatch,zero_add,generatedPrecision,one_pow] using h
  | succ j ih =>
    intro A hH v
    let K := eliminatedPrecision (scaleIndex n (j+1)) α (fun _=>1) A
    let a := stationaryNoise n α j K v
    let w := stationaryRoot (scaleIndex n (j+1)) α (fun _=>1) A (finestAmplitude n j a)
    have hK : (historyPrecision n j α (fun _ _=>1) K).PosDef := by
      simpa only [K,one_pow] using historyPrecision_eliminated_posDef n j α (fun _ _=>1) A hH
    have hC : (conditionalPrecision (scaleIndex n (j+1)) α (fun _=>1) A).PosDef := by
      simpa only [one_pow] using conditionalPrecision_posDef n j α (fun _ _=>1) A hH
    have ha := ih K hK v
    have he := stationaryRoot_cost (scaleIndex n (j+1)) α (fun _=>1) A hC (finestAmplitude n j a)
    unfold SU2WilsonAveragedStiffness.historyCost at ha ⊢
    simp only [one_pow] at ha ⊢
    rw [generatedPrecision]
    simp only [one_pow]
    change quadratic A (extendL (scaleIndex n (j+1)) w) + α *
      (MaxwellAveragedBackgroundSoft.penalty (fun _ _=>1) n (j+1) (complexHistory n j v a) +
        MaxwellAveragedBackgroundSoft.mass (MaxwellAveragedBackgroundSoft.finest n (j+1)
          (complexHistory n j v a)-MaxwellAveragedBackground.block (fun _=>1)
          (extendL (scaleIndex n (j+1)) w))) =
        quadratic (generatedPrecision n α (fun _ _=>1) j K) v
    rw [complexHistory_finest]
    change quadratic K (MaxwellAveragedBackgroundSoft.finest n (j+1) (complexHistory n j v a)) +
      α * MaxwellAveragedBackgroundSoft.penalty (fun _ _=>1) n (j+1) (complexHistory n j v a) = _ at ha
    rw [complexHistory_finest] at ha
    change quadratic A (extendL (scaleIndex n (j+1)) w) + α *
      MaxwellAveragedBackgroundSoft.mass (finestAmplitude n j a-
        MaxwellAveragedBackground.block (fun _=>1) (extendL (scaleIndex n (j+1)) w)) =
      quadratic K (finestAmplitude n j a) at he
    linarith only [ha,he]


/-! ## Comparison of counting norms -/

private lemma curlMass_le_linkMass {n : ℕ} (A : Link 4 n→ℂ) (μ ν : Fin 4) (h : μ≠ν) :
    (∑ x : Site 4 n,‖MaxwellAveragedBackground.curlAt (fun _=>1) A x μ ν‖) ≤
      2*∑ e : Link 4 n,‖A e‖ := by
  have hshift (i k : Fin 4) :
      (∑ x : Site 4 n,‖A (x+step i,k)‖) = ∑ x : Site 4 n,‖A (x,k)‖ := by
    let E : Site 4 n ≃ Site 4 n := Equiv.addRight (step i : Site 4 n)
    exact Equiv.sum_comp E (fun x : Site 4 n => ‖A (x,k)‖)
  calc
    _ ≤ ∑ x : Site 4 n, (‖A (x,μ)‖+‖A (x+step μ,ν)‖+
        ‖A (x+step ν,μ)‖+‖A (x,ν)‖) := by
      apply sum_le_sum
      intro x _
      simp only [MaxwellAveragedBackground.curlAt,one_mul]
      have h1 := norm_sub_le (A (x,μ)+A (x+step μ,ν)-A (x+step ν,μ)) (A (x,ν))
      have h2 := norm_sub_le (A (x,μ)+A (x+step μ,ν)) (A (x+step ν,μ))
      have h3 := norm_add_le (A (x,μ)) (A (x+step μ,ν))
      linarith only [h1,h2,h3]
    _ = 2*((∑ x : Site 4 n,‖A (x,μ)‖)+(∑ x : Site 4 n,‖A (x,ν)‖)) := by
      simp only [sum_add_distrib,hshift]
      ring
    _ ≤ _ := by
      rw [Fintype.sum_prod_type,sum_comm]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      calc
        _ = ∑ k ∈ ({μ,ν} : Finset (Fin 4)), ∑ x : Site 4 n,‖A (x,k)‖ := by
          rw [sum_insert (by simp [h]),sum_singleton]
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=>sum_nonneg (fun _ _=>norm_nonneg _))

/-- No depth-uniform bound on total link motion can hold for the actual
elementary Gaussian response columns, even with a fixed current and parent
torus and identity reference field. -/
theorem no_uniform_elementary_response_linkMass :
    ∀ M : ℝ, ∃ (j : ℕ) (x : Site 4 (doubleIndex 0)),
      M < ∑ e : Link 4 (scaleIndex (doubleIndex 0) (j+1)),
        ‖historyResponse 0 j (elementaryCurvatureLoad 0 j plane01 x) e‖ := by
  intro M
  obtain ⟨c,hc,h⟩ := exists_fixed_geometry_elementary_response_growth
  have hg : Tendsto (fun k : ℕ => (4:ℝ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have he : ∀ᶠ k : ℕ in atTop, 2*M/c+1 ≤ (4:ℝ)^k := hg.eventually_ge_atTop _
  obtain ⟨j,hj⟩ := he.exists
  obtain ⟨x,hx⟩ := h j
  refine ⟨j,x,?_⟩
  have h' : 2*M < c*(4:ℝ)^(j+1) := by
    have hm := (div_le_iff₀ hc).mp (le_trans (by linarith : 2*M/c ≤ 2*M/c+1) hj)
    have hp : 0 < c*(4:ℝ)^j := by positivity
    rw [pow_succ]
    nlinarith only [hm,hp]
  have h'' := curlMass_le_linkMass
    (historyResponse 0 j (elementaryCurvatureLoad 0 j plane01 x)) 0 1 (by decide)
  linarith only [h',hx,h'']


/-- The full oldest Maxwell energy of each elementary response stays
bounded by one at every depth. -/
theorem elementaryCurvatureLoad_oldest_energy_le (n j : ℕ) (plane : Plane 4)
    (x : Site 4 (doubleIndex n)) :
    MaxwellAveragedBackground.energy (fun _=>1)
      (historyResponse n j (elementaryCurvatureLoad n j plane x)) ≤ 1 := by
  let H := generatedConditional n j 4 (fun _ _=>1)
  let r := elementaryCurvatureLoad n j plane x
  let z := H⁻¹ *ᵥ r
  let v := extendL n z
  let k := doubleIndex n
  let A := maxwellPrecision (scaleIndex k (j+1)) (fun _=>1)
  let a := stationaryNoise k 4 j A v
  have h := stationaryNoise_historyCost k 4 j A (identityHistory_posDef k j) v
  unfold SU2WilsonAveragedStiffness.historyCost at h
  simp only [one_pow,complexHistory_finest] at h
  change quadratic A (finestAmplitude k j a) + 4 *
      MaxwellAveragedBackgroundSoft.penalty (fun _ _=>1) k (j+1) (complexHistory k j v a) =
    quadratic (kineticPrecision k j) v at h
  rw [show A = maxwellPrecision (scaleIndex k (j+1)) (fun _=>1) from rfl,
    maxwellPrecision_quadratic] at h
  have hp := MaxwellAveragedBackgroundSoft.penalty_nonneg (fun _ _=>1) k (j+1) (complexHistory k j v a)
  have hq : quadratic H z ≤ 1 := by
    have hH : H.PosDef :=
      generatedConditional_posDef (by norm_num) n j (fun _ _=>1) (by intros; simp)
    have he : quadratic H z = quadratic H⁻¹ r := by
      unfold quadratic
      rw [inverse_mulVec H hH r,real_dot_symm]
    rw [he]
    exact elementaryCurvatureLoad_inverse_cost_le n j plane x
  have hc : quadratic H z = quadratic (kineticPrecision k j) v +
      4*MaxwellAveragedBackgroundSoft.mass (MaxwellAveragedBackground.block (fun _=>1) v) := by
    dsimp only [H]
    rw [conditional_identity,conditionalPrecision_quadratic]
  have hb := MaxwellAveragedBackgroundSoft.mass_nonneg (MaxwellAveragedBackground.block (fun _=>1) v)
  change MaxwellAveragedBackground.energy (fun _=>1) (finestAmplitude k j a) ≤ _
  linarith only [h,hp,hq,hc,hb]

end Mettapedia.QuantumTheory.YangMills.WilsonGaussianHistoryResponse
