import Mettapedia.ProbabilityTheory.GaussianQuadraticMoments
import Mettapedia.ProbabilityTheory.FiniteRangeLogDet


/-!
# Finite-row quadratic Gaussian sources and their moving minima

A positive conditional precision H may dominate a rectangular source Gram
C* C without an ambient counting-metric lower bound. Its source covariance
C H^-1 C* is then at most identity. The exact positive tilt has entropy
bounded by the number of source rows, rather than the integration dimension.

Every retained mean remains in the attained, source-dependent minimum shift.
The real and complex product-Lebesgue conventions differ by a factor two;
all inverse-coupling normalizations and empty source spaces are retained.
These are exact quadratic integrals, not nonlinear Gibbs estimates.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000
noncomputable section
open Finset Matrix MeasureTheory
open scoped Classical ComplexOrder Matrix Topology
namespace Mettapedia.ProbabilityTheory.GaussianQuadraticSources
open GaussianMatrixIntegral GaussianQuadraticElimination GaussianQuadraticMoments
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def tiltedPrecision (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ) (t : ℝ) : Matrix ι ι ℂ :=
  H-(t:ℂ) • (C.conjTranspose*C)

def sourceCovariance (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ) : Matrix κ κ ℂ :=
  C*H⁻¹*C.conjTranspose

def sourcePrecision (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ) (t : ℝ) : Matrix κ κ ℂ :=
  1-(t:ℂ) • sourceCovariance H C

omit [DecidableEq ι] [DecidableEq κ] in
lemma quadratic_gram (C : Matrix κ ι ℂ) (v : ι→ℂ) :
    quadratic (C.conjTranspose*C) v=∑i,‖(C*ᵥv) i‖^2 := by
  exact congrArg Complex.re (gram_quadratic C v)

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
lemma tiltedPrecision_isHermitian (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ)
    (t : ℝ) (hH : H.IsHermitian) : (tiltedPrecision H C t).IsHermitian := by
  simp only [Matrix.IsHermitian,tiltedPrecision,Matrix.conjTranspose_sub,
    Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hH.eq]

omit [DecidableEq ι] [DecidableEq κ] in
lemma tiltedPrecision_quadratic (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ)
    (t : ℝ) (v : ι→ℂ) :
    quadratic (tiltedPrecision H C t) v=quadratic H v-t*(∑i,‖(C*ᵥv) i‖^2) := by
  simp only [tiltedPrecision,quadratic,Matrix.sub_mulVec,Matrix.smul_mulVec,
    dotProduct_sub,dotProduct_smul,smul_eq_mul,Complex.sub_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [gram_quadratic C v,Complex.ofReal_re]

omit [DecidableEq ι] [DecidableEq κ] in
lemma tiltedPrecision_posDef (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ)
    (hH : H.PosDef) (hC : ∀v, (∑i,‖(C*ᵥv) i‖^2)≤quadratic H v)
    {t : ℝ} (ht : 0≤t) (ht1 : t<1) : (tiltedPrecision H C t).PosDef := by
  have hh:=tiltedPrecision_isHermitian H C t hH.isHermitian
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  refine ⟨hh,fun v hv=>?_⟩
  have hq : 0<quadratic H v := (Complex.pos_iff.mp
    ((Matrix.posDef_iff_dotProduct_mulVec.mp hH).2 hv)).1
  have hp:=mul_le_mul_of_nonneg_left (hC v) ht
  have hl : (1-t)*quadratic H v≤quadratic (tiltedPrecision H C t) v := by
    rw [tiltedPrecision_quadratic]
    nlinarith only [hp]
  exact Complex.pos_iff.mpr ⟨(mul_pos (sub_pos.mpr ht1) hq).trans_le hl,
    (quadratic_im_zero _ hh v).symm⟩

omit [Fintype κ] [DecidableEq κ] in
lemma sourceCovariance_isHermitian (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ)
    (hH : H.IsHermitian) : (sourceCovariance H C).IsHermitian := by
  simp only [Matrix.IsHermitian,sourceCovariance,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,hH.inv.eq,Matrix.mul_assoc]

omit [DecidableEq κ] in
lemma sourceCovariance_quadratic (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ)
    (v : κ→ℂ) : quadratic (sourceCovariance H C) v=
      quadratic H⁻¹ (C.conjTranspose*ᵥv) := by
  unfold quadratic sourceCovariance
  simp only [←Matrix.mulVec_mulVec]
  rw [adjoint_dot C.conjTranspose v (H⁻¹*ᵥ(C.conjTranspose*ᵥv)),Matrix.conjTranspose_conjTranspose]

omit [DecidableEq κ] in
lemma sourceCovariance_nonneg (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ)
    (hH : H.PosDef) (v : κ→ℂ) : 0≤quadratic (sourceCovariance H C) v := by
  rw [sourceCovariance_quadratic]
  exact (Complex.nonneg_iff.mp (hH.inv.posSemidef.dotProduct_mulVec_nonneg _)).1

omit [DecidableEq κ] in
lemma sourceCovariance_upper (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ)
    (hH : H.PosDef) {δ : ℝ} (hδ : 0<δ)
    (hC : ∀v,δ*(∑i,‖(C*ᵥv) i‖^2)≤quadratic H v) (v : κ→ℂ) :
    quadratic (sourceCovariance H C) v≤(∑i,‖v i‖^2)/δ := by
  let d:=C.conjTranspose*ᵥv
  let y:=H⁻¹*ᵥd
  have hy : H*ᵥy=d := inverse_mulVec H hH d
  have he : quadratic H y=quadratic H⁻¹ d := by
    unfold quadratic
    rw [hy]
    exact real_dot_symm y d
  have hd : (star (C*ᵥy) ⬝ᵥ v).re=quadratic H y := by
    rw [adjoint_dot C y v]
    change (star y ⬝ᵥ d).re=_
    rw [←hy]
    rfl
  have hc:=mul_le_mul_of_nonneg_left (hC y) hδ.le
  have hs:=square_norm_sub ((δ:ℂ) • (C*ᵥy)) v
  simp only [Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,←mul_sum,star_smul,Complex.star_def,Complex.conj_ofReal,
    smul_dotProduct,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hs
  rw [hd] at hs
  have hn : 0≤∑i,‖(δ:ℂ)*(C*ᵥy) i-v i‖^2 := sum_nonneg (fun _ _=>sq_nonneg _)
  rw [hs] at hn
  rw [sourceCovariance_quadratic,←he]
  apply (le_div_iff₀ hδ).mpr
  nlinarith only [hc,hn]

lemma sourcePrecision_quadratic (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ)
    (t : ℝ) (v : κ→ℂ) :
    quadratic (sourcePrecision H C t) v=(∑i,‖v i‖^2)-t*quadratic (sourceCovariance H C) v := by
  simp only [sourcePrecision,quadratic,Matrix.sub_mulVec,Matrix.smul_mulVec,
    Matrix.one_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul,Complex.sub_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,←normSum_eq_dot,Complex.ofReal_re]

omit [Fintype κ] in
lemma sourcePrecision_isHermitian (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ)
    (t : ℝ) (hH : H.IsHermitian) : (sourcePrecision H C t).IsHermitian := by
  have h:=sourceCovariance_isHermitian H C hH
  simp only [Matrix.IsHermitian,sourcePrecision,Matrix.conjTranspose_sub,
    Matrix.conjTranspose_one,Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,h.eq]

lemma sourcePrecision_bounds (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ)
    (hH : H.PosDef) (hC : ∀v, (∑i,‖(C*ᵥv) i‖^2)≤quadratic H v)
    {t : ℝ} (ht : 0≤t) (v : κ→ℂ) :
    (1-t)*(∑i,‖v i‖^2)≤quadratic (sourcePrecision H C t) v ∧
      quadratic (sourcePrecision H C t) v≤(∑i,‖v i‖^2) := by
  have hu:=sourceCovariance_upper H C hH zero_lt_one (by simpa using hC) v
  simp only [div_one] at hu
  have hl:=sourceCovariance_nonneg H C hH v
  rw [sourcePrecision_quadratic]
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left hu ht]
  · nlinarith only [mul_nonneg ht hl]

lemma sourcePrecision_posDef (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ)
    (hH : H.PosDef) (hC : ∀v, (∑i,‖(C*ᵥv) i‖^2)≤quadratic H v)
    {t : ℝ} (ht : 0≤t) (ht1 : t<1) : (sourcePrecision H C t).PosDef :=
  posDef_of_lower _ (sourcePrecision_isHermitian H C t hH.isHermitian)
    (sub_pos.mpr ht1) (fun v=>(sourcePrecision_bounds H C hH hC ht v).1)

lemma sourcePrecision_logdet_bounds (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ)
    (hH : H.PosDef) (hC : ∀v, (∑i,‖(C*ᵥv) i‖^2)≤quadratic H v)
    {t : ℝ} (ht : 0≤t) (ht1 : t<1) :
    (Fintype.card κ:ℝ)*Real.log (1-t)≤Real.log (sourcePrecision H C t).det.re ∧
      Real.log (sourcePrecision H C t).det.re≤0 := by
  have hpos:=sourcePrecision_posDef H C hH hC ht ht1
  rw [FiniteRangeLogDet.logdet_eq _ hpos]
  have hb (i : κ):=FiniteRangeLogDet.eigenvalues_bounds _ hpos.isHermitian (γ:=1-t) (M:=1)
    (fun v=>(sourcePrecision_bounds H C hH hC ht v).1)
    (fun v=>by simpa only [one_mul] using (sourcePrecision_bounds H C hH hC ht v).2) i
  constructor
  · calc
      _ = ∑i : κ,Real.log (1-t) := by simp
      _ ≤ _ := sum_le_sum (fun i _=>Real.log_le_log (sub_pos.mpr ht1) (hb i).1)
  · apply (sum_le_sum (g:=fun _ : κ=>(0:ℝ)) (fun i _=>?_)).trans_eq (by simp)
    simpa only [Real.log_one] using Real.log_le_log (hpos.eigenvalues_pos i) (hb i).2


lemma tiltedPrecision_det (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ)
    (hH : H.PosDef) (t : ℝ) :
    (tiltedPrecision H C t).det=H.det*(sourcePrecision H C t).det := by
  let A : Matrix ι κ ℂ:=(t:ℂ) • (H⁻¹*C.conjTranspose)
  have he : H*(1-A*C)=tiltedPrecision H C t := by
    dsimp only [A,tiltedPrecision]
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.smul_mul,Matrix.mul_smul]
    simp only [←Matrix.mul_assoc,Matrix.mul_nonsing_inv H
      ((Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit),Matrix.one_mul]
  have hr : (1-A*C).det=(sourcePrecision H C t).det := by
    rw [Matrix.det_one_sub_mul_comm A C]
    congr 1
    dsimp only [A,sourcePrecision,sourceCovariance]
    rw [Matrix.mul_smul,Matrix.mul_assoc]
  rw [←he,Matrix.det_mul,hr]

lemma tiltedPrecision_det_re (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ)
    (hH : H.PosDef) (t : ℝ) :
    (tiltedPrecision H C t).det.re=H.det.re*(sourcePrecision H C t).det.re := by
  rw [tiltedPrecision_det H C hH t,Complex.mul_re,
    (Complex.pos_iff.mp hH.det_pos).2.symm,zero_mul,sub_zero]

lemma partition_tilt_ratio (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ)
    (hH : H.PosDef) (hC : ∀v, (∑i,‖(C*ᵥv) i‖^2)≤quadratic H v)
    {t : ℝ} (ht : 0≤t) (ht1 : t<1) :
    partition (tiltedPrecision H C t)/partition H=1/(sourcePrecision H C t).det.re := by
  rw [partition_ratio _ _ (tiltedPrecision_posDef H C hH hC ht ht1) hH,
    tiltedPrecision_det_re H C hH t]
  field_simp [(Complex.pos_iff.mp hH.det_pos).1.ne']

lemma log_partition_tilt_bounds (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ)
    (hH : H.PosDef) (hC : ∀v, (∑i,‖(C*ᵥv) i‖^2)≤quadratic H v)
    {t : ℝ} (ht : 0≤t) (ht1 : t<1) :
    0≤Real.log (partition (tiltedPrecision H C t)/partition H) ∧
      Real.log (partition (tiltedPrecision H C t)/partition H)≤
        -(Fintype.card κ:ℝ)*Real.log (1-t) := by
  rw [partition_tilt_ratio H C hH hC ht ht1,one_div,Real.log_inv]
  have h:=sourcePrecision_logdet_bounds H C hH hC ht ht1
  constructor <;> linarith only [h.1,h.2]


def sourceEnergy (C : Matrix κ ι ℂ) (m z : ι→ℂ) : ℝ :=
  (∑i,‖(C*ᵥ(z+m)) i‖^2)/2

def sourceVector (C : Matrix κ ι ℂ) (m : ι→ℂ) : ι→ℂ :=
  C.conjTranspose*ᵥ(C*ᵥm)

def minimumShift (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ) (t : ℝ) (m : ι→ℂ) : ℝ :=
  t*(∑i,‖(C*ᵥm) i‖^2)/2+
    t^2*quadratic (tiltedPrecision H C t)⁻¹ (sourceVector C m)/2

def shiftedCenter (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ) (t : ℝ) (m : ι→ℂ) : ι→ℂ :=
  (t:ℂ) • ((tiltedPrecision H C t)⁻¹*ᵥ(sourceVector C m))

omit [DecidableEq ι] [DecidableEq κ] in
lemma sourceEnergy_add (C : Matrix κ ι ℂ) (m z : ι→ℂ) :
    sourceEnergy C m z=(∑i,‖(C*ᵥz) i‖^2)/2+(∑i,‖(C*ᵥm) i‖^2)/2+
      source (sourceVector C m) z := by
  rw [sourceEnergy,←quadratic_gram C (z+m),
    quadratic_add _ (Matrix.isHermitian_conjTranspose_mul_self C),quadratic_gram,quadratic_gram]
  have he : (star z ⬝ᵥ ((C.conjTranspose*C)*ᵥm)).re=source (sourceVector C m) z := by
    rw [←Matrix.mulVec_mulVec,real_dot_symm]
    rfl
  rw [he]
  ring

omit [DecidableEq κ] in
lemma complete_source (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ)
    (t : ℝ) (m z : ι→ℂ) (hT : (tiltedPrecision H C t).PosDef) :
    quadratic H z/2-t*sourceEnergy C m z=
      quadratic (tiltedPrecision H C t) (z-shiftedCenter H C t m)/2-minimumShift H C t m := by
  have h:=complete_square (tiltedPrecision H C t) hT (sourceVector C m) z t
  rw [tiltedPrecision_quadratic] at h
  rw [sourceEnergy_add]
  unfold minimumShift shiftedCenter
  linarith only [h]

omit [DecidableEq κ] in
lemma minimumShift_attained (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ)
    (t : ℝ) (m : ι→ℂ) (hT : (tiltedPrecision H C t).PosDef) :
    quadratic H (shiftedCenter H C t m)/2-t*sourceEnergy C m (shiftedCenter H C t m)=
      -minimumShift H C t m := by
  rw [complete_source H C t m _ hT,sub_self]
  simp only [quadratic,Matrix.mulVec_zero,dotProduct_zero,Complex.zero_re,zero_div,zero_sub]

omit [DecidableEq κ] in
lemma source_potential_lower (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ)
    (t : ℝ) (m z : ι→ℂ) (hT : (tiltedPrecision H C t).PosDef) :
    -minimumShift H C t m≤quadratic H z/2-t*sourceEnergy C m z := by
  rw [complete_source H C t m z hT]
  have hq : 0≤quadratic (tiltedPrecision H C t) (z-shiftedCenter H C t m) :=
    (Complex.nonneg_iff.mp (hT.posSemidef.dotProduct_mulVec_nonneg _)).1
  linarith only [hq]

omit [DecidableEq κ] in
lemma density_completed_source (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ)
    (t : ℝ) (m z : ι→ℂ) (hT : (tiltedPrecision H C t).PosDef) :
    density H z*Real.exp (t*sourceEnergy C m z)=
      Real.exp (minimumShift H C t m)*density (tiltedPrecision H C t) (z-shiftedCenter H C t m) := by
  have h:=complete_source H C t m z hT
  simp only [density,←Real.exp_add]
  congr 1
  change -quadratic H z/2+t*sourceEnergy C m z=
    minimumShift H C t m+ -quadratic (tiltedPrecision H C t) (z-shiftedCenter H C t m)/2
  linarith only [h]

lemma integral_sourceEnergy (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ)
    (t : ℝ) (m : ι→ℂ) (hT : (tiltedPrecision H C t).PosDef) :
    (∫z : ι→ℂ,density H z*Real.exp (t*sourceEnergy C m z))=
      Real.exp (minimumShift H C t m)*partition (tiltedPrecision H C t) := by
  simp_rw [density_completed_source H C t m _ hT]
  rw [integral_const_mul,integral_sub_right_eq_self]
  rfl

lemma sourceEnergy_moment (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ)
    (hH : H.PosDef) (t : ℝ) (m : ι→ℂ) (hT : (tiltedPrecision H C t).PosDef) :
    (∫z : ι→ℂ,Real.exp (t*sourceEnergy C m z) ∂law H)=
      Real.exp (minimumShift H C t m)*(partition (tiltedPrecision H C t)/partition H) := by
  rw [integral_law H hH,integral_sourceEnergy H C t m hT]
  ring

lemma sourceEnergy_exp_integrable (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ)
    (hH : H.PosDef) (t : ℝ) (m : ι→ℂ) (hT : (tiltedPrecision H C t).PosDef) :
    Integrable (fun z : ι→ℂ=>Real.exp (t*sourceEnergy C m z)) (law H) := by
  by_contra hi
  have h:=sourceEnergy_moment H C hH t m hT
  rw [integral_undef hi] at h
  have hp:=mul_pos (Real.exp_pos (minimumShift H C t m))
    (div_pos (partition_pos _ hT) (partition_pos _ hH))
  linarith only [h,hp]

/-- The full retained mean remains in the attained minimum shift. The
remaining logarithmic entropy depends only on the number of selected rows. -/
theorem sourceEnergy_entropy (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ)
    (hH : H.PosDef) (hC : ∀v, (∑i,‖(C*ᵥv) i‖^2)≤quadratic H v)
    {t : ℝ} (ht : 0≤t) (ht1 : t<1) (m : ι→ℂ) :
    0≤Real.log (∫z : ι→ℂ,Real.exp (t*sourceEnergy C m z) ∂law H)-minimumShift H C t m ∧
      Real.log (∫z : ι→ℂ,Real.exp (t*sourceEnergy C m z) ∂law H)-minimumShift H C t m≤
        -(Fintype.card κ:ℝ)*Real.log (1-t) := by
  have hT:=tiltedPrecision_posDef H C hH hC ht ht1
  rw [sourceEnergy_moment H C hH t m hT,Real.log_mul (Real.exp_pos _).ne'
    (div_pos (partition_pos _ hT) (partition_pos _ hH)).ne',Real.log_exp,add_sub_cancel_left]
  exact log_partition_tilt_bounds H C hH hC ht ht1

omit [DecidableEq κ] in
/-- Exact source-dependent minimum shifts are bounded by the transported
mean energy, not by the ambient dimension or a newly chosen entropy. -/
theorem minimumShift_bounds (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ)
    (hH : H.PosDef) (hC : ∀v, (∑i,‖(C*ᵥv) i‖^2)≤quadratic H v)
    {t : ℝ} (ht : 0≤t) (ht1 : t<1) (m : ι→ℂ) :
    t*(∑i,‖(C*ᵥm) i‖^2)/2≤minimumShift H C t m ∧
      minimumShift H C t m≤t/(1-t)*(∑i,‖(C*ᵥm) i‖^2)/2 := by
  have hT:=tiltedPrecision_posDef H C hH hC ht ht1
  have hq : 0≤quadratic (tiltedPrecision H C t)⁻¹ (sourceVector C m) :=
    (Complex.nonneg_iff.mp (hT.inv.posSemidef.dotProduct_mulVec_nonneg _)).1
  have hkin (v : ι→ℂ) : (1-t)*(∑i,‖(C*ᵥv) i‖^2)≤quadratic (tiltedPrecision H C t) v := by
    rw [tiltedPrecision_quadratic]
    nlinarith only [hC v]
  have hu:=sourceCovariance_upper (tiltedPrecision H C t) C hT (sub_pos.mpr ht1) hkin (C*ᵥm)
  rw [sourceCovariance_quadratic] at hu
  change quadratic (tiltedPrecision H C t)⁻¹ (sourceVector C m)≤(∑i,‖(C*ᵥm) i‖^2)/(1-t) at hu
  constructor
  · unfold minimumShift
    nlinarith only [mul_nonneg (sq_nonneg t) hq]
  · calc
      minimumShift H C t m≤t*(∑i,‖(C*ᵥm) i‖^2)/2+
          t^2*((∑i,‖(C*ᵥm) i‖^2)/(1-t))/2 := by
        unfold minimumShift
        have h:=mul_le_mul_of_nonneg_left hu (sq_nonneg t)
        linarith only [h]
      _ = _ := by field_simp [(sub_pos.mpr ht1).ne'];ring


omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
lemma mulVec_im_zero (A : Matrix κ ι ℂ) (hA : ∀i k,(A i k).im=0)
    (v : ι→ℂ) (hv : ∀i,(v i).im=0) : ∀i,((A*ᵥv) i).im=0 := by
  intro i
  simp only [Matrix.mulVec,dotProduct,Complex.im_sum,Complex.mul_im,hA,hv,
    mul_zero,zero_mul,zero_add,sum_const_zero]

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
lemma tiltedPrecision_real (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ) (t : ℝ)
    (hH : ∀i k,(H i k).im=0) (hC : ∀i k,(C i k).im=0) :
    ∀i k,(tiltedPrecision H C t i k).im=0 := by
  have hg:=real_entries_mul _ _ (real_entries_conjTranspose C hC) hC
  intro i k
  simp only [tiltedPrecision,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
    Complex.sub_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,hH,hg,
    mul_zero,zero_mul,add_zero,sub_zero]

omit [DecidableEq κ] in
lemma shiftedCenter_real (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ) (t : ℝ)
    (hH : ∀i k,(H i k).im=0) (hC : ∀i k,(C i k).im=0) (m : ι→ℝ) :
    ∀i,(shiftedCenter H C t (realEmbed m) i).im=0 := by
  have hCm:=mulVec_im_zero C hC (realEmbed m) (fun _=>rfl)
  have hd:=mulVec_im_zero C.conjTranspose (real_entries_conjTranspose C hC) _ hCm
  have hz:=mulVec_im_zero (tiltedPrecision H C t)⁻¹
    (real_entries_inv _ (tiltedPrecision_real H C t hH hC)) (sourceVector C (realEmbed m)) hd
  intro i
  simp only [shiftedCenter,Pi.smul_apply,smul_eq_mul,Complex.mul_im,
    Complex.ofReal_im,Complex.ofReal_re,hz,mul_zero,zero_mul,add_zero]

lemma integral_realLaw (H : Matrix ι ι ℂ) (hH : H.PosDef)
    (hR : ∀i k,(H i k).im=0) (f : (ι→ℝ)→ℝ) :
    (∫z,f z ∂realLaw H)=(∫z,realDensity H z*f z)/realPartition H := by
  rw [realLaw,integral_smul_measure,ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (realPartition_pos H hH hR).le,smul_eq_mul]
  have he : (∫z,f z ∂realRawMeasure H)=∫z,realDensity H z*f z := by
    rw [realRawMeasure,integral_withDensity_eq_integral_toReal_smul]
    · apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun z=>by
        simp only [ENNReal.toReal_ofReal (show 0≤realDensity H z from Real.exp_nonneg _),smul_eq_mul])
    · exact ENNReal.measurable_ofReal.comp (measurable_realDensity H)
    · exact Filter.Eventually.of_forall (fun _=>ENNReal.ofReal_lt_top)
  rw [he]
  ring

lemma sourceEnergy_real_moment (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ)
    (hH : H.PosDef) (hR : ∀i k,(H i k).im=0) (hC : ∀i k,(C i k).im=0)
    (t : ℝ) (m : ι→ℝ) (hT : (tiltedPrecision H C t).PosDef) :
    (∫z : ι→ℝ,Real.exp (t*sourceEnergy C (realEmbed m) (realEmbed z)) ∂realLaw H)=
      Real.exp (minimumShift H C t (realEmbed m))*
        (realPartition (tiltedPrecision H C t)/realPartition H) := by
  let b:=fun i=>(shiftedCenter H C t (realEmbed m) i).re
  have hb : realEmbed b=shiftedCenter H C t (realEmbed m) := by
    funext i
    apply Complex.ext
    · rfl
    · exact (shiftedCenter_real H C t hR hC m i).symm
  have he (z : ι→ℝ) : realEmbed z-shiftedCenter H C t (realEmbed m)=realEmbed (z-b) := by
    rw [←hb]
    ext i
    simp only [realEmbed,Pi.sub_apply,Complex.ofReal_sub]
  rw [integral_realLaw H hH hR]
  change (∫z : ι→ℝ,density H (realEmbed z)*Real.exp (t*sourceEnergy C (realEmbed m) (realEmbed z)))/_= _
  simp_rw [density_completed_source H C t (realEmbed m) _ hT,he]
  change (∫z : ι→ℝ,Real.exp (minimumShift H C t (realEmbed m))*
    realDensity (tiltedPrecision H C t) (z-b))/_=_
  rw [integral_const_mul,integral_sub_right_eq_self]
  unfold realPartition
  ring

lemma log_real_partition_tilt_bounds (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ)
    (hH : H.PosDef) (hR : ∀i k,(H i k).im=0) (hCr : ∀i k,(C i k).im=0)
    (hC : ∀v, (∑i,‖(C*ᵥv) i‖^2)≤quadratic H v)
    {t : ℝ} (ht : 0≤t) (ht1 : t<1) :
    0≤Real.log (realPartition (tiltedPrecision H C t)/realPartition H) ∧
      Real.log (realPartition (tiltedPrecision H C t)/realPartition H)≤
        -(Fintype.card κ:ℝ)/2*Real.log (1-t) := by
  have hT:=tiltedPrecision_posDef H C hH hC ht ht1
  have hTr:=tiltedPrecision_real H C t hR hCr
  have hp:=realPartition_pos H hH hR
  have htp:=realPartition_pos _ hT hTr
  have he : 2*Real.log (realPartition (tiltedPrecision H C t)/realPartition H)=
      Real.log (partition (tiltedPrecision H C t)/partition H) := by
    rw [partition_real_split _ hTr,partition_real_split H hR,
      Real.log_div htp.ne' hp.ne',
      Real.log_div (mul_pos htp htp).ne' (mul_pos hp hp).ne',
      Real.log_mul htp.ne' htp.ne',Real.log_mul hp.ne' hp.ne']
    ring
  have h:=log_partition_tilt_bounds H C hH hC ht ht1
  constructor <;> linarith only [he,h.1,h.2]

theorem sourceEnergy_real_entropy (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ)
    (hH : H.PosDef) (hR : ∀i k,(H i k).im=0) (hCr : ∀i k,(C i k).im=0)
    (hC : ∀v, (∑i,‖(C*ᵥv) i‖^2)≤quadratic H v)
    {t : ℝ} (ht : 0≤t) (ht1 : t<1) (m : ι→ℝ) :
    0≤Real.log (∫z : ι→ℝ,Real.exp (t*sourceEnergy C (realEmbed m) (realEmbed z)) ∂realLaw H)-
      minimumShift H C t (realEmbed m) ∧
    Real.log (∫z : ι→ℝ,Real.exp (t*sourceEnergy C (realEmbed m) (realEmbed z)) ∂realLaw H)-
      minimumShift H C t (realEmbed m)≤ -(Fintype.card κ:ℝ)/2*Real.log (1-t) := by
  have hT:=tiltedPrecision_posDef H C hH hC ht ht1
  have hTr:=tiltedPrecision_real H C t hR hCr
  rw [sourceEnergy_real_moment H C hH hR hCr t m hT,Real.log_mul (Real.exp_pos _).ne'
    (div_pos (realPartition_pos _ hT hTr) (realPartition_pos _ hH hR)).ne',
    Real.log_exp,add_sub_cancel_left]
  exact log_real_partition_tilt_bounds H C hH hR hCr hC ht ht1


omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
lemma scaled_gram (C : Matrix κ ι ℂ) {β : ℝ} (hβ : 0≤β) :
    (Real.sqrt β • C).conjTranspose*(Real.sqrt β • C)=β • (C.conjTranspose*C) := by
  rw [Matrix.conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,Real.mul_self_sqrt hβ]

omit [DecidableEq ι] [DecidableEq κ] in
lemma normSquare_scaled (C : Matrix κ ι ℂ) {β : ℝ} (hβ : 0≤β) (z : ι→ℂ) :
    (∑i,‖((Real.sqrt β • C)*ᵥz) i‖^2)=β*(∑i,‖(C*ᵥz) i‖^2) := by
  simp only [Matrix.smul_mulVec,Pi.smul_apply,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg β),mul_pow,Real.sq_sqrt hβ,←Finset.mul_sum]

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
lemma tiltedPrecision_scaled (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ) (t : ℝ)
    {β : ℝ} (hβ : 0≤β) :
    tiltedPrecision (β • H) (Real.sqrt β • C) t=β • tiltedPrecision H C t := by
  simp only [tiltedPrecision,scaled_gram C hβ,smul_sub]
  rw [smul_comm (t:ℂ) β (C.conjTranspose*C)]

omit [DecidableEq ι] [DecidableEq κ] in
lemma sourceEnergy_scaled (C : Matrix κ ι ℂ) {β : ℝ} (hβ : 0≤β) (m z : ι→ℂ) :
    sourceEnergy (Real.sqrt β • C) m z=β*sourceEnergy C m z := by
  rw [sourceEnergy,normSquare_scaled C hβ]
  unfold sourceEnergy
  ring

omit [DecidableEq ι] [DecidableEq κ] in
lemma sourceVector_scaled (C : Matrix κ ι ℂ) {β : ℝ} (hβ : 0≤β) (m : ι→ℂ) :
    sourceVector (Real.sqrt β • C) m=β • sourceVector C m := by
  simp only [sourceVector,Matrix.conjTranspose_smul,star_trivial,
    Matrix.smul_mulVec,Matrix.mulVec_smul,smul_smul,Real.mul_self_sqrt hβ]

omit [DecidableEq κ] in
lemma minimumShift_scaled (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ) (t : ℝ)
    {β : ℝ} (hβ : 0<β) (m : ι→ℂ) (hT : (tiltedPrecision H C t).PosDef) :
    minimumShift (β • H) (Real.sqrt β • C) t m=β*minimumShift H C t m := by
  have he : β • sourceVector C m=(β:ℂ) • sourceVector C m := by
    ext i
    simp only [Pi.smul_apply,Complex.real_smul,smul_eq_mul]
  rw [minimumShift,normSquare_scaled C hβ.le,tiltedPrecision_scaled H C t hβ.le,
    sourceVector_scaled C hβ.le,inverse_real_smul _ hT hβ,quadratic_real_scale,he,quadratic_real_smul]
  unfold minimumShift
  field_simp

omit [DecidableEq ι] [DecidableEq κ] in
lemma scaled_domination (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ)
    (hC : ∀v, (∑i,‖(C*ᵥv) i‖^2)≤quadratic H v)
    {β : ℝ} (hβ : 0≤β) (v : ι→ℂ) :
    (∑i,‖((Real.sqrt β • C)*ᵥv) i‖^2)≤quadratic (β • H) v := by
  rw [normSquare_scaled C hβ,quadratic_real_scale]
  exact mul_le_mul_of_nonneg_left (hC v) hβ

/-- The entropy bound is independent of inverse coupling. The classical
source-minimum shift has precisely its original beta normalization. -/
theorem sourceEnergy_scaled_entropy (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ)
    (hH : H.PosDef) (hC : ∀v, (∑i,‖(C*ᵥv) i‖^2)≤quadratic H v)
    {β t : ℝ} (hβ : 0<β) (ht : 0≤t) (ht1 : t<1) (m : ι→ℂ) :
    0≤Real.log (∫z : ι→ℂ,Real.exp (t*β*sourceEnergy C m z) ∂law (β • H))-β*minimumShift H C t m ∧
      Real.log (∫z : ι→ℂ,Real.exp (t*β*sourceEnergy C m z) ∂law (β • H))-β*minimumShift H C t m≤
        -(Fintype.card κ:ℝ)*Real.log (1-t) := by
  have hT:=tiltedPrecision_posDef H C hH hC ht ht1
  have h:=sourceEnergy_entropy (β • H) (Real.sqrt β • C) (hH.smul hβ)
    (scaled_domination H C hC hβ.le) ht ht1 m
  simpa only [sourceEnergy_scaled C hβ.le,minimumShift_scaled H C t hβ m hT,mul_assoc] using h

theorem sourceEnergy_scaled_real_entropy (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ)
    (hH : H.PosDef) (hR : ∀i k,(H i k).im=0) (hCr : ∀i k,(C i k).im=0)
    (hC : ∀v, (∑i,‖(C*ᵥv) i‖^2)≤quadratic H v)
    {β t : ℝ} (hβ : 0<β) (ht : 0≤t) (ht1 : t<1) (m : ι→ℝ) :
    0≤Real.log (∫z : ι→ℝ,Real.exp (t*β*sourceEnergy C (realEmbed m) (realEmbed z)) ∂realLaw (β • H))-
      β*minimumShift H C t (realEmbed m) ∧
    Real.log (∫z : ι→ℝ,Real.exp (t*β*sourceEnergy C (realEmbed m) (realEmbed z)) ∂realLaw (β • H))-
      β*minimumShift H C t (realEmbed m)≤ -(Fintype.card κ:ℝ)/2*Real.log (1-t) := by
  have hT:=tiltedPrecision_posDef H C hH hC ht ht1
  have h:=sourceEnergy_real_entropy (β • H) (Real.sqrt β • C) (hH.smul hβ)
    (real_entries_real_smul H hR β) (real_entries_real_smul C hCr (Real.sqrt β))
    (scaled_domination H C hC hβ.le) ht ht1 m
  simpa only [sourceEnergy_scaled C hβ.le,minimumShift_scaled H C t hβ (realEmbed m) hT,mul_assoc] using h


lemma sourceEnergy_moment_pos (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ)
    (hH : H.PosDef) (t : ℝ) (m : ι→ℂ) (hT : (tiltedPrecision H C t).PosDef) :
    0<∫z : ι→ℂ,Real.exp (t*sourceEnergy C m z) ∂law H := by
  rw [sourceEnergy_moment H C hH t m hT]
  exact mul_pos (Real.exp_pos _) (div_pos (partition_pos _ hT) (partition_pos _ hH))

lemma sourceEnergy_real_moment_pos (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ)
    (hH : H.PosDef) (hR : ∀i k,(H i k).im=0) (hCr : ∀i k,(C i k).im=0)
    (t : ℝ) (m : ι→ℝ) (hT : (tiltedPrecision H C t).PosDef) :
    0<∫z : ι→ℝ,Real.exp (t*sourceEnergy C (realEmbed m) (realEmbed z)) ∂realLaw H := by
  rw [sourceEnergy_real_moment H C hH hR hCr t m hT]
  exact mul_pos (Real.exp_pos _)
    (div_pos (realPartition_pos _ hT (tiltedPrecision_real H C t hR hCr))
      (realPartition_pos _ hH hR))

lemma sourceEnergy_real_exp_integrable (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ)
    (hH : H.PosDef) (hR : ∀i k,(H i k).im=0) (hCr : ∀i k,(C i k).im=0)
    (t : ℝ) (m : ι→ℝ) (hT : (tiltedPrecision H C t).PosDef) :
    Integrable (fun z : ι→ℝ=>Real.exp (t*sourceEnergy C (realEmbed m) (realEmbed z))) (realLaw H) := by
  by_contra hi
  have hp:=sourceEnergy_real_moment_pos H C hH hR hCr t m hT
  rw [integral_undef hi] at hp
  exact lt_irrefl _ hp


lemma sourceEnergy_scaled_moment_pos (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ)
    (hH : H.PosDef) (hC : ∀v, (∑i,‖(C*ᵥv) i‖^2)≤quadratic H v)
    {β t : ℝ} (hβ : 0<β) (ht : 0≤t) (ht1 : t<1) (m : ι→ℂ) :
    0<∫z : ι→ℂ,Real.exp (t*β*sourceEnergy C m z) ∂law (β • H) := by
  have h:=sourceEnergy_moment_pos (β • H) (Real.sqrt β • C) (hH.smul hβ) t m
    (tiltedPrecision_posDef _ _ (hH.smul hβ) (scaled_domination H C hC hβ.le) ht ht1)
  simpa only [sourceEnergy_scaled C hβ.le,mul_assoc] using h

lemma sourceEnergy_scaled_real_moment_pos (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ)
    (hH : H.PosDef) (hR : ∀i k,(H i k).im=0) (hCr : ∀i k,(C i k).im=0)
    (hC : ∀v, (∑i,‖(C*ᵥv) i‖^2)≤quadratic H v)
    {β t : ℝ} (hβ : 0<β) (ht : 0≤t) (ht1 : t<1) (m : ι→ℝ) :
    0<∫z : ι→ℝ,Real.exp (t*β*sourceEnergy C (realEmbed m) (realEmbed z)) ∂realLaw (β • H) := by
  have h:=sourceEnergy_real_moment_pos (β • H) (Real.sqrt β • C) (hH.smul hβ)
    (real_entries_real_smul H hR β) (real_entries_real_smul C hCr (Real.sqrt β)) t m
    (tiltedPrecision_posDef _ _ (hH.smul hβ) (scaled_domination H C hC hβ.le) ht ht1)
  simpa only [sourceEnergy_scaled C hβ.le,mul_assoc] using h

/-- Completion of the actual penalized quadratic, allowing gauge zero
modes of its fine part. Only the conditional precision is inverted. -/
lemma penalized_cost_split {τ : Type*} [Fintype τ] [DecidableEq τ]
    (A : Matrix ι ι ℂ) (Q : Matrix τ ι ℂ) (α : ℝ)
    (hH : (A+(α:ℂ) • (Q.conjTranspose*Q)).PosDef) (v : τ→ℂ) (w : ι→ℂ) :
    quadratic A w+α*(∑i,‖v i-(Q*ᵥw) i‖^2)=
      quadratic ((α:ℂ) • 1-(α:ℂ)^2 •
        (Q*(A+(α:ℂ) • (Q.conjTranspose*Q))⁻¹*Q.conjTranspose)) v+
      quadratic (A+(α:ℂ) • (Q.conjTranspose*Q))
        (w-minimizer (A+(α:ℂ) • (Q.conjTranspose*Q)) Q α v) := by
  let H:=A+(α:ℂ) • (Q.conjTranspose*Q)
  let m:=minimizer H Q α v
  have hm : H*ᵥm=(α:ℂ) • (Q.conjTranspose*ᵥv) := minimizer_stationary H Q α hH v
  have hcost:=minimizer_cost A Q α hH v
  have hq (z : ι→ℂ) : quadratic H z=quadratic A z+α*(∑i,‖(Q*ᵥz) i‖^2) := by
    simp only [H,quadratic,Matrix.add_mulVec,Matrix.smul_mulVec,dotProduct_add,
      dotProduct_smul,smul_eq_mul,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero,gram_quadratic,Complex.ofReal_re]
  have hc (z : ι→ℂ) : (star z ⬝ᵥ (H*ᵥm)).re=α*(star v ⬝ᵥ (Q*ᵥz)).re := by
    rw [hm,dotProduct_smul,←adjoint_dot Q z v]
    simp only [smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    rw [real_dot_symm]
  have hcenter : quadratic A m+α*(∑i,‖(Q*ᵥm) i‖^2)=α*(star v ⬝ᵥ (Q*ᵥm)).re := by
    have h:=hc m
    change quadratic H m=_ at h
    rw [hq m] at h
    exact h
  have hs:=quadratic_sub H hH.isHermitian w m
  rw [hq w,hq m,hc w] at hs
  rw [square_norm_sub] at hcost ⊢
  change quadratic A m+α*((∑i,‖v i‖^2)+(∑i,‖(Q*ᵥm) i‖^2)-2*(star v ⬝ᵥ (Q*ᵥm)).re)=_ at hcost
  change quadratic A w+α*((∑i,‖v i‖^2)+(∑i,‖(Q*ᵥw) i‖^2)-2*(star v ⬝ᵥ (Q*ᵥw)).re)=
    _+quadratic H (w-m)
  linarith only [hcost,hs,hcenter]


omit [DecidableEq ι] [DecidableEq κ] in
/-- A real row matrix splits its norm into the two real color components. -/
lemma normSquare_real_split (C : Matrix κ ι ℂ) (hC : ∀i k,(C i k).im=0) (z : ι→ℂ) :
    (∑i,‖(C*ᵥz) i‖^2)=(∑i,‖(C*ᵥrealEmbed (fun k=>(z k).re)) i‖^2)+
      (∑i,‖(C*ᵥrealEmbed (fun k=>(z k).im)) i‖^2) := by
  have hg:=real_entries_mul _ _ (real_entries_conjTranspose C hC) hC
  simp_rw [←quadratic_gram C]
  exact quadratic_real_split _ hg z


/-- The moving minimum is exactly the difference of the unsourced and
sourced coarse Schur forms. This retains the full produced source on the
coarse field, including its off-diagonal terms. -/
theorem penalized_minimumShift_eq {τ : Type*} [Fintype τ] [DecidableEq τ]
    (A : Matrix ι ι ℂ) (Q : Matrix τ ι ℂ) (C : Matrix κ ι ℂ) (α t : ℝ)
    (hH : (A+(α:ℂ) • (Q.conjTranspose*Q)).PosDef)
    (hT : (tiltedPrecision (A+(α:ℂ) • (Q.conjTranspose*Q)) C t).PosDef)
    (v : τ→ℂ) :
    minimumShift (A+(α:ℂ) • (Q.conjTranspose*Q)) C t
        (minimizer (A+(α:ℂ) • (Q.conjTranspose*Q)) Q α v)=
      (quadratic ((α:ℂ) • 1-(α:ℂ)^2 •
        (Q*(A+(α:ℂ) • (Q.conjTranspose*Q))⁻¹*Q.conjTranspose)) v-
       quadratic ((α:ℂ) • 1-(α:ℂ)^2 •
        (Q*(tiltedPrecision (A+(α:ℂ) • (Q.conjTranspose*Q)) C t)⁻¹*Q.conjTranspose)) v)/2 := by
  let H:=A+(α:ℂ) • (Q.conjTranspose*Q)
  let At:=tiltedPrecision A C t
  let Ht:=tiltedPrecision H C t
  let G:=(α:ℂ) • 1-(α:ℂ)^2 • (Q*H⁻¹*Q.conjTranspose)
  let Gt:=(α:ℂ) • 1-(α:ℂ)^2 • (Q*Ht⁻¹*Q.conjTranspose)
  let m:=minimizer H Q α v
  have hsplit : At+(α:ℂ) • (Q.conjTranspose*Q)=Ht := by
    dsimp only [At,Ht,H,tiltedPrecision]
    abel
  have hAt : (At+(α:ℂ) • (Q.conjTranspose*Q)).PosDef := by
    rw [hsplit]
    exact hT
  let mt:=minimizer (At+(α:ℂ) • (Q.conjTranspose*Q)) Q α v
  have hc (w : ι→ℂ) : quadratic At w+α*(∑i,‖v i-(Q*ᵥw) i‖^2)=
      quadratic G v+quadratic H (w-m)-t*(∑i,‖(C*ᵥw) i‖^2) := by
    have hb:=penalized_cost_split A Q α hH v w
    change quadratic A w+α*(∑i,‖v i-(Q*ᵥw) i‖^2)=quadratic G v+quadratic H (w-m) at hb
    rw [show quadratic At w=quadratic A w-t*(∑i,‖(C*ᵥw) i‖^2) from
      tiltedPrecision_quadratic A C t w]
    linarith only [hb]
  have hmt:=penalized_cost_split At Q α hAt v mt
  change quadratic At mt+α*(∑i,‖v i-(Q*ᵥmt) i‖^2)=
    quadratic ((α:ℂ) • 1-(α:ℂ)^2 • (Q*(At+(α:ℂ) • (Q.conjTranspose*Q))⁻¹*Q.conjTranspose)) v+
      quadratic (At+(α:ℂ) • (Q.conjTranspose*Q)) (mt-mt) at hmt
  rw [sub_self] at hmt
  simp only [quadratic,Matrix.mulVec_zero,dotProduct_zero,Complex.zero_re,add_zero] at hmt
  change quadratic At mt+α*(∑i,‖v i-(Q*ᵥmt) i‖^2)=
    quadratic ((α:ℂ) • 1-(α:ℂ)^2 • (Q*(At+(α:ℂ) • (Q.conjTranspose*Q))⁻¹*Q.conjTranspose)) v at hmt
  rw [hsplit] at hmt
  change quadratic At mt+α*(∑i,‖v i-(Q*ᵥmt) i‖^2)=quadratic Gt v at hmt
  have hl:=source_potential_lower H C t m (mt-m) hT
  have hadd : mt-m+m=mt := by abel
  simp only [sourceEnergy,hadd] at hl
  have hcmt:=hc mt
  let z:=shiftedCenter H C t m
  let w:=z+m
  have hwm : w-m=z := by dsimp only [w];abel
  have ha:=minimumShift_attained H C t m hT
  change quadratic H z/2-t*((∑i,‖(C*ᵥw) i‖^2)/2)= -minimumShift H C t m at ha
  have hcw:=hc w
  rw [hwm] at hcw
  have hw:=penalized_cost_split At Q α hAt v w
  change quadratic At w+α*(∑i,‖v i-(Q*ᵥw) i‖^2)=
    quadratic ((α:ℂ) • 1-(α:ℂ)^2 • (Q*(At+(α:ℂ) • (Q.conjTranspose*Q))⁻¹*Q.conjTranspose)) v+
      quadratic (At+(α:ℂ) • (Q.conjTranspose*Q)) (w-mt) at hw
  rw [hsplit] at hw
  change quadratic At w+α*(∑i,‖v i-(Q*ᵥw) i‖^2)=quadratic Gt v+quadratic Ht (w-mt) at hw
  have hp : 0≤quadratic Ht (w-mt) :=
    (Complex.nonneg_iff.mp (hT.posSemidef.dotProduct_mulVec_nonneg _)).1
  change minimumShift H C t m=(quadratic G v-quadratic Gt v)/2
  linarith only [hmt,hl,hcmt,ha,hcw,hw,hp]

/-- A fine kinetic source fits the coarse Schur cost at the same source
rate. Positivity of the unchanged penalty is essential; no positive lower
bound on the coarse gauge or harmonic directions is assumed. -/
theorem penalized_minimumShift_le {τ : Type*} [Fintype τ] [DecidableEq τ]
    (A : Matrix ι ι ℂ) (Q : Matrix τ ι ℂ) (C : Matrix κ ι ℂ)
    {α t : ℝ} (hα : 0≤α) (ht : 0≤t) (ht1 : t<1)
    (hH : (A+(α:ℂ) • (Q.conjTranspose*Q)).PosDef)
    (hC : ∀w, (∑i,‖(C*ᵥw) i‖^2)≤quadratic A w) (v : τ→ℂ) :
    minimumShift (A+(α:ℂ) • (Q.conjTranspose*Q)) C t
        (minimizer (A+(α:ℂ) • (Q.conjTranspose*Q)) Q α v)≤
      t*quadratic ((α:ℂ) • 1-(α:ℂ)^2 •
        (Q*(A+(α:ℂ) • (Q.conjTranspose*Q))⁻¹*Q.conjTranspose)) v/2 := by
  let H:=A+(α:ℂ) • (Q.conjTranspose*Q)
  let G:=(α:ℂ) • 1-(α:ℂ)^2 • (Q*H⁻¹*Q.conjTranspose)
  let m:=minimizer H Q α v
  have hquad (w : ι→ℂ) : quadratic H w=quadratic A w+α*(∑i,‖(Q*ᵥw) i‖^2) := by
    simp only [H,quadratic,Matrix.add_mulVec,Matrix.smul_mulVec,dotProduct_add,
      dotProduct_smul,smul_eq_mul,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero,gram_quadratic,Complex.ofReal_re]
  have hCH (w : ι→ℂ) : (∑i,‖(C*ᵥw) i‖^2)≤quadratic H w := by
    rw [hquad]
    exact (hC w).trans (le_add_of_nonneg_right (mul_nonneg hα (sum_nonneg (fun _ _=>sq_nonneg _))))
  have hT:=tiltedPrecision_posDef H C hH hCH ht ht1
  let z:=shiftedCenter H C t m
  let w:=z+m
  have hb:=penalized_cost_split A Q α hH v w
  change quadratic A w+α*(∑i,‖v i-(Q*ᵥw) i‖^2)=quadratic G v+quadratic H (w-m) at hb
  have hwm : w-m=z := by dsimp only [w];abel
  rw [hwm] at hb
  have hz : 0≤quadratic H z :=
    (Complex.nonneg_iff.mp (hH.posSemidef.dotProduct_mulVec_nonneg z)).1
  have hbase : quadratic G v≤quadratic A w+α*(∑i,‖v i-(Q*ᵥw) i‖^2) := by
    linarith only [hb,hz]
  have hscore:=hC w
  have hpen : 0≤α*(∑i,‖v i-(Q*ᵥw) i‖^2) :=
    mul_nonneg hα (sum_nonneg (fun _ _=>sq_nonneg _))
  have hscale:=mul_le_mul_of_nonneg_left hbase (sub_nonneg.mpr ht1.le)
  have hpay:=mul_le_mul_of_nonneg_left
    (show (∑i,‖(C*ᵥw) i‖^2)≤quadratic A w+α*(∑i,‖v i-(Q*ᵥw) i‖^2) by
      linarith only [hscore,hpen]) ht
  have hmin:=minimumShift_attained H C t m hT
  change quadratic H z/2-t*((∑i,‖(C*ᵥw) i‖^2)/2)= -minimumShift H C t m at hmin
  change minimumShift H C t m≤t*quadratic G v/2
  nlinarith only [hb,hscale,hpay,hmin]

#print axioms sourceCovariance_upper
#print axioms sourceEnergy_scaled_entropy
#print axioms sourceEnergy_scaled_real_entropy
#print axioms penalized_minimumShift_eq
#print axioms penalized_minimumShift_le

end Mettapedia.ProbabilityTheory.GaussianQuadraticSources
