import Mettapedia.ProbabilityTheory.GaussianQuadraticSources
import Mettapedia.ProbabilityTheory.GaussianQuadraticElimination
import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-!
# Gaussian source bounds for real Hilbert row maps

A real linear row map determines its full Gaussian precision through its
Gram matrix. A dominated real source map contributes at most half its
number of rows times `-log (1-t)` to the logarithmic moment. All densities,
normalizations and integrability statements use the real-coordinate law.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open Finset Matrix MeasureTheory
open scoped Classical InnerProductSpace ComplexOrder
namespace Mettapedia.ProbabilityTheory.GaussianRealRows
open GaussianQuadraticElimination GaussianQuadraticMoments GaussianQuadraticSources
variable {ι κ F : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def gram (L : (ι→ℝ) →ₗ[ℝ] F) : Matrix ι ι ℂ :=
  (Matrix.gram ℝ (fun i => L (Pi.single i 1))).map (algebraMap ℝ ℂ)

omit [Fintype ι] in
lemma gram_real (L : (ι→ℝ) →ₗ[ℝ] F) (i j : ι) : (gram L i j).im=0 := rfl

omit [Fintype ι] in
lemma gram_isHermitian (L : (ι→ℝ) →ₗ[ℝ] F) : (gram L).IsHermitian := by
  apply Matrix.ext
  intro i j
  change star (⟪L (Pi.single j 1),L (Pi.single i 1)⟫_ℝ : ℂ)=
    (⟪L (Pi.single i 1),L (Pi.single j 1)⟫_ℝ : ℂ)
  simp only [Complex.star_def,Complex.conj_ofReal,real_inner_comm]

lemma sum_columns (L : (ι→ℝ) →ₗ[ℝ] F) (x : ι→ℝ) :
    (∑ i,x i • L (Pi.single i 1))=L x := by
  simp_rw [←map_smul]
  rw [←map_sum]
  congr 1
  funext j
  simp [Pi.single_apply,smul_eq_mul]

lemma gram_real_quadratic (L : (ι→ℝ) →ₗ[ℝ] F) (x : ι→ℝ) :
    quadratic (gram L) (realEmbed x)=‖L x‖^2 := by
  have he : quadratic (gram L) (realEmbed x)=
      star x ⬝ᵥ ((Matrix.gram ℝ (fun i => L (Pi.single i 1))) *ᵥ x) := by
    simp only [quadratic,gram,realEmbed,Matrix.mulVec,dotProduct,Matrix.map_apply,
      Complex.re_sum,Complex.mul_re,Pi.star_apply,Complex.star_def,Complex.conj_ofReal,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,sub_zero]
    rfl
  rw [he,Matrix.star_dotProduct_gram_mulVec,sum_columns,real_inner_self_eq_norm_sq]

lemma gram_quadratic (L : (ι→ℝ) →ₗ[ℝ] F) (z : ι→ℂ) :
    quadratic (gram L) z=‖L (fun i => (z i).re)‖^2+‖L (fun i => (z i).im)‖^2 := by
  rw [quadratic_real_split _ (gram_real L),gram_real_quadratic,gram_real_quadratic]

omit [DecidableEq ι] in
lemma complex_mass (z : ι→ℂ) :
    (∑ i,‖z i‖^2)=(∑ i,(z i).re^2)+(∑ i,(z i).im^2) := by
  simp only [Complex.sq_norm,Complex.normSq_apply,←pow_two,sum_add_distrib]

lemma gram_lower (L : (ι→ℝ) →ₗ[ℝ] F) {γ : ℝ}
    (h : ∀x : ι→ℝ, γ*(∑i,(x i)^2)≤‖L x‖^2) (z : ι→ℂ) :
    γ*(∑i,‖z i‖^2)≤quadratic (gram L) z := by
  rw [complex_mass,gram_quadratic,mul_add]
  exact add_le_add (h _) (h _)

lemma gram_posDef (L : (ι→ℝ) →ₗ[ℝ] F) {γ : ℝ} (hγ : 0<γ)
    (h : ∀x : ι→ℝ,γ*(∑i,(x i)^2)≤‖L x‖^2) : (gram L).PosDef :=
  posDef_of_lower _ (gram_isHermitian L) hγ (gram_lower L h)

/-- Complex matrix of an actual real coordinate row map. -/
def rows (C : (ι→ℝ) →ₗ[ℝ] (κ→ℝ)) : Matrix κ ι ℂ :=
  (LinearMap.toMatrix' C).map (algebraMap ℝ ℂ)

omit [Fintype κ] [DecidableEq κ] in
lemma rows_real (C : (ι→ℝ) →ₗ[ℝ] (κ→ℝ)) (i : κ) (j : ι) : (rows C i j).im=0 := rfl

omit [Fintype κ] [DecidableEq κ] in
lemma rows_mulVec (C : (ι→ℝ) →ₗ[ℝ] (κ→ℝ)) (x : ι→ℝ) :
    rows C *ᵥ realEmbed x=realEmbed (C x) := by
  funext i
  have he := congrFun (LinearMap.toMatrix'_mulVec C x) i
  change (∑j,((LinearMap.toMatrix' C i j:ℝ):ℂ)*(x j:ℂ))=((C x i:ℝ):ℂ)
  simpa only [Matrix.mulVec,dotProduct,←Complex.ofReal_mul,←Complex.ofReal_sum] using congrArg (fun r : ℝ => (r:ℂ)) he

omit [DecidableEq κ] in
lemma rows_real_mass (C : (ι→ℝ) →ₗ[ℝ] (κ→ℝ)) (x : ι→ℝ) :
    (∑i,‖(rows C*ᵥrealEmbed x) i‖^2)=∑i,(C x i)^2 := by
  rw [rows_mulVec]
  simp only [realEmbed,Complex.norm_real,Real.norm_eq_abs,sq_abs]

omit [DecidableEq κ] in
lemma rows_domination (L : (ι→ℝ) →ₗ[ℝ] F) (C : (ι→ℝ) →ₗ[ℝ] (κ→ℝ))
    (h : ∀x : ι→ℝ,(∑i,(C x i)^2)≤‖L x‖^2) (z : ι→ℂ) :
    (∑i,‖(rows C*ᵥz) i‖^2)≤quadratic (gram L) z := by
  have hR := real_entries_mul (rows C).conjTranspose (rows C)
    (real_entries_conjTranspose _ (rows_real C)) (rows_real C)
  rw [←GaussianQuadraticSources.quadratic_gram,quadratic_real_split _ hR,
    GaussianQuadraticSources.quadratic_gram,GaussianQuadraticSources.quadratic_gram,
    rows_real_mass,rows_real_mass,gram_quadratic]
  exact add_le_add (h _) (h _)

/-- The canonical real-coordinate law of the complete Hilbert row norm. -/
def law (L : (ι→ℝ) →ₗ[ℝ] F) (β : ℝ) : Measure (ι→ℝ) := realLaw (β • gram L)

lemma density_eq (L : (ι→ℝ) →ₗ[ℝ] F) (β : ℝ) (x : ι→ℝ) :
    realDensity (β • gram L) x=Real.exp (-β*‖L x‖^2/2) := by
  unfold realDensity GaussianMatrixIntegral.density
  change Real.exp (-quadratic (β • gram L) (realEmbed x)/2)=_
  rw [quadratic_real_scale,gram_real_quadratic]
  congr 1
  ring

lemma law_probability (L : (ι→ℝ) →ₗ[ℝ] F) {γ β : ℝ} (hγ : 0<γ) (hβ : 0<β)
    (h : ∀x : ι→ℝ,γ*(∑i,(x i)^2)≤‖L x‖^2) : IsProbabilityMeasure (law L β) :=
  isProbability_realLaw _ ((gram_posDef L hγ h).smul hβ) (real_entries_real_smul _ (gram_real L) β)

omit [DecidableEq κ] in
lemma sourceEnergy_rows (C : (ι→ℝ) →ₗ[ℝ] (κ→ℝ)) (x : ι→ℝ) :
    sourceEnergy (rows C) 0 (realEmbed x)=(∑i,(C x i)^2)/2 := by
  unfold sourceEnergy
  rw [add_zero,rows_real_mass]

omit [DecidableEq κ] in
lemma minimumShift_zero (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ) (t : ℝ) :
    minimumShift H C t 0=0 := by
  simp [minimumShift,sourceVector,quadratic]

lemma source_entropy (L : (ι→ℝ) →ₗ[ℝ] F) (C : (ι→ℝ) →ₗ[ℝ] (κ→ℝ))
    {γ β t : ℝ} (hγ : 0<γ) (hβ : 0<β) (ht : 0≤t) (ht1 : t<1)
    (hL : ∀x : ι→ℝ,γ*(∑i,(x i)^2)≤‖L x‖^2)
    (hC : ∀x : ι→ℝ,(∑i,(C x i)^2)≤‖L x‖^2) :
    0≤Real.log (∫x,Real.exp ((t*β/2)*(∑i,(C x i)^2)) ∂law L β) ∧
      Real.log (∫x,Real.exp ((t*β/2)*(∑i,(C x i)^2)) ∂law L β) ≤
        -(Fintype.card κ:ℝ)/2*Real.log (1-t) := by
  have h := sourceEnergy_scaled_real_entropy (gram L) (rows C) (gram_posDef L hγ hL)
    (gram_real L) (rows_real C) (rows_domination L C hC) hβ ht ht1 (0 : ι→ℝ)
  have he (x : ι→ℝ) : t*β*sourceEnergy (rows C) 0 (realEmbed x)=
      (t*β/2)*(∑i,(C x i)^2) := by
    rw [sourceEnergy_rows]
    ring
  simp only [show realEmbed (0 : ι→ℝ)=0 by rfl,minimumShift_zero,mul_zero,sub_zero] at h
  simpa only [he,law] using h


lemma source_moment_pos (L : (ι→ℝ) →ₗ[ℝ] F) (C : (ι→ℝ) →ₗ[ℝ] (κ→ℝ))
    {γ β t : ℝ} (hγ : 0<γ) (hβ : 0<β) (ht : 0≤t) (ht1 : t<1)
    (hL : ∀x : ι→ℝ,γ*(∑i,(x i)^2)≤‖L x‖^2)
    (hC : ∀x : ι→ℝ,(∑i,(C x i)^2)≤‖L x‖^2) :
    0<∫x,Real.exp ((t*β/2)*(∑i,(C x i)^2)) ∂law L β := by
  have h := sourceEnergy_scaled_real_moment_pos (gram L) (rows C) (gram_posDef L hγ hL)
    (gram_real L) (rows_real C) (rows_domination L C hC) hβ ht ht1 (0 : ι→ℝ)
  have he (x : ι→ℝ) : t*β*sourceEnergy (rows C) 0 (realEmbed x)=
      (t*β/2)*(∑i,(C x i)^2) := by
    rw [sourceEnergy_rows]
    ring
  simpa only [show realEmbed (0 : ι→ℝ)=0 by rfl,he,law] using h

lemma source_integrable (L : (ι→ℝ) →ₗ[ℝ] F) (C : (ι→ℝ) →ₗ[ℝ] (κ→ℝ))
    {γ β t : ℝ} (hγ : 0<γ) (hβ : 0<β) (ht : 0≤t) (ht1 : t<1)
    (hL : ∀x : ι→ℝ,γ*(∑i,(x i)^2)≤‖L x‖^2)
    (hC : ∀x : ι→ℝ,(∑i,(C x i)^2)≤‖L x‖^2) :
    Integrable (fun x => Real.exp ((t*β/2)*(∑i,(C x i)^2))) (law L β) := by
  by_contra hi
  have hp := source_moment_pos L C hγ hβ ht ht1 hL hC
  rw [integral_undef hi] at hp
  exact lt_irrefl _ hp

lemma source_moment_le (L : (ι→ℝ) →ₗ[ℝ] F) (C : (ι→ℝ) →ₗ[ℝ] (κ→ℝ))
    {γ β t : ℝ} (hγ : 0<γ) (hβ : 0<β) (ht : 0≤t) (ht1 : t<1)
    (hL : ∀x : ι→ℝ,γ*(∑i,(x i)^2)≤‖L x‖^2)
    (hC : ∀x : ι→ℝ,(∑i,(C x i)^2)≤‖L x‖^2) :
    (∫x,Real.exp ((t*β/2)*(∑i,(C x i)^2)) ∂law L β) ≤
      Real.exp (-(Fintype.card κ:ℝ)/2*Real.log (1-t)) := by
  exact (Real.log_le_iff_le_exp (source_moment_pos L C hγ hβ ht ht1 hL hC)).mp
    (source_entropy L C hγ hβ ht ht1 hL hC).2

end Mettapedia.ProbabilityTheory.GaussianRealRows
