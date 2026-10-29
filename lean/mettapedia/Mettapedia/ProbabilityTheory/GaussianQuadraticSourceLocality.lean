import Mettapedia.ProbabilityTheory.GaussianQuadraticSources
import Mettapedia.ProbabilityTheory.LocalizedResolvent

/-!
# Spatial locality of quadratic Gaussian sources

Weighted matrix products on a common pseudometric space control the exact
coarse Schur interaction produced by finite-row quadratic sources. The
Woodbury identity moves its only sourced inverse to the source space.
There the coercivity is `1-t`, independent of the conditional matrix size.
The spatial estimates include coincident indices and require explicit row
budgets; they do not assert locality for an arbitrary source matrix.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 512
noncomputable section
open Finset Matrix
open scoped Classical ComplexOrder Matrix Topology
namespace Mettapedia.ProbabilityTheory.GaussianQuadraticSourceLocality
open GaussianQuadraticSources GaussianQuadraticElimination LocalizedResolvent

section RectangularBounds
variable {ι κ τ X : Type*} [Fintype ι] [Fintype κ] [Fintype τ] [PseudoMetricSpace X]

omit [Fintype κ] in
lemma rectangular_weighted_mul (x : κ→X) (y : ι→X) (z : τ→X)
    (A : Matrix κ ι ℂ) (B : Matrix ι τ ℂ) {η R S : ℝ} (hη : 0≤η) (hS : 0≤S)
    (hA : ∀i,∑k,Real.exp (η*dist (x i) (y k))*‖A i k‖≤R)
    (hB : ∀k,∑j,Real.exp (η*dist (y k) (z j))*‖B k j‖≤S) :
    ∀i,∑j,Real.exp (η*dist (x i) (z j))*‖(A*B) i j‖≤R*S := by
  intro i
  have he (j : τ) (k : ι) :
      Real.exp (η*dist (x i) (z j))*‖A i k*B k j‖≤
      (Real.exp (η*dist (x i) (y k))*‖A i k‖)*
        (Real.exp (η*dist (y k) (z j))*‖B k j‖) := by
    have hx:=Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (dist_triangle (x i) (y k) (z j)) hη)
    rw [mul_add,Real.exp_add] at hx
    rw [norm_mul]
    nlinarith only [mul_le_mul_of_nonneg_right hx (mul_nonneg (norm_nonneg (A i k)) (norm_nonneg (B k j)))]
  calc
    _≤∑j,∑k,(Real.exp (η*dist (x i) (y k))*‖A i k‖)*
        (Real.exp (η*dist (y k) (z j))*‖B k j‖) := by
      apply sum_le_sum
      intro j _
      calc
        _≤Real.exp (η*dist (x i) (z j))*(∑k,‖A i k*B k j‖) :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.exp_nonneg _)
        _=∑k,Real.exp (η*dist (x i) (z j))*‖A i k*B k j‖ := by rw [mul_sum]
        _≤_:=sum_le_sum (fun k _=>he j k)
    _=∑k,(Real.exp (η*dist (x i) (y k))*‖A i k‖)*
        (∑j,Real.exp (η*dist (y k) (z j))*‖B k j‖) := by
      rw [sum_comm]
      simp only [mul_sum]
    _≤∑k,(Real.exp (η*dist (x i) (y k))*‖A i k‖)*S :=
      sum_le_sum (fun k _=>mul_le_mul_of_nonneg_left (hB k) (by positivity))
    _=(∑k,Real.exp (η*dist (x i) (y k))*‖A i k‖)*S := by rw [sum_mul]
    _≤R*S:=mul_le_mul_of_nonneg_right (hA i) hS

lemma gram_weighted_rows (x : ι→X) (a : κ→X) (C : Matrix κ ι ℂ)
    {η R S : ℝ} (hη : 0≤η) (hR : 0≤R)
    (hrow : ∀k,∑i,Real.exp (η*dist (a k) (x i))*‖C k i‖≤R)
    (hcol : ∀i,∑k,Real.exp (η*dist (x i) (a k))*‖C k i‖≤S) :
    ∀i,∑j,Real.exp (η*dist (x i) (x j))*‖(C.conjTranspose*C) i j‖≤S*R := by
  apply rectangular_weighted_mul x a x C.conjTranspose C hη hR _ hrow
  intro i
  simpa only [Matrix.conjTranspose_apply,norm_star] using hcol i

lemma outer_weighted_total (x : ι→X) (a : κ→X) (C D : Matrix κ ι ℂ)
    {η R S : ℝ} (hη : 0≤η) (hS : 0≤S)
    (hC : ∀k,∑i,Real.exp (η*dist (a k) (x i))*‖C k i‖≤R)
    (hD : ∀k,∑i,Real.exp (η*dist (a k) (x i))*‖D k i‖≤S) :
    (∑i,∑j,Real.exp (η*dist (x i) (x j))*‖(C.conjTranspose*D) i j‖)≤
      (Fintype.card κ:ℝ)*R*S := by
  have he (i j : ι) (k : κ) :
      Real.exp (η*dist (x i) (x j))*‖star (C k i)*D k j‖≤
        (Real.exp (η*dist (a k) (x i))*‖C k i‖)*
          (Real.exp (η*dist (a k) (x j))*‖D k j‖) := by
    have hd:=dist_triangle (x i) (a k) (x j)
    rw [dist_comm (x i) (a k)] at hd
    have hx:=Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hd hη)
    rw [mul_add,Real.exp_add] at hx
    rw [norm_mul,norm_star]
    nlinarith only [mul_le_mul_of_nonneg_right hx (mul_nonneg (norm_nonneg (C k i)) (norm_nonneg (D k j)))]
  calc
    _≤∑i,∑j,∑k,(Real.exp (η*dist (a k) (x i))*‖C k i‖)*
        (Real.exp (η*dist (a k) (x j))*‖D k j‖) := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      calc
        _≤Real.exp (η*dist (x i) (x j))*(∑k,‖star (C k i)*D k j‖) :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.exp_nonneg _)
        _=∑k,Real.exp (η*dist (x i) (x j))*‖star (C k i)*D k j‖ := by rw [mul_sum]
        _≤_:=sum_le_sum (fun k _=>he i j k)
    _=∑i,∑k,∑j,(Real.exp (η*dist (a k) (x i))*‖C k i‖)*
        (Real.exp (η*dist (a k) (x j))*‖D k j‖) := by
      apply sum_congr rfl
      intro i _
      exact sum_comm
    _=∑k,∑i,∑j,(Real.exp (η*dist (a k) (x i))*‖C k i‖)*
        (Real.exp (η*dist (a k) (x j))*‖D k j‖) := sum_comm
    _=∑k,(∑i,Real.exp (η*dist (a k) (x i))*‖C k i‖)*
        (∑j,Real.exp (η*dist (a k) (x j))*‖D k j‖) := by
      simp only [mul_sum,sum_mul]
      apply sum_congr rfl
      intro k _
      exact sum_comm
    _≤∑_k : κ,R*S := sum_le_sum (fun k _=>
      (mul_le_mul_of_nonneg_left (hD k) (by positivity)).trans
        (mul_le_mul_of_nonneg_right (hC k) hS))
    _=_:=by simp only [sum_const,card_univ,nsmul_eq_mul];ring

end RectangularBounds


section TiltedBounds
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [PseudoMetricSpace ι]

omit [DecidableEq ι] in
lemma weightedRows_mono_rate (A : Matrix ι ι ℂ) {η ε R : ℝ} (hη : η≤ε)
    (hA : WeightedRows A ε R) : WeightedRows A η R := by
  intro i
  apply (sum_le_sum (fun j _=>mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hη dist_nonneg)) (norm_nonneg (A i j)))).trans
  exact hA i

omit [DecidableEq ι] in
lemma weightedRows_smul (A : Matrix ι ι ℂ) (s : ℂ) {η R : ℝ}
    (hA : WeightedRows A η R) : WeightedRows (s • A) η (‖s‖*R) := by
  intro i
  calc
    _=‖s‖*(∑j,Real.exp (η*dist i j)*‖A i j‖) := by
      simp only [Matrix.smul_apply,norm_smul,Finset.mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    _≤_:=mul_le_mul_of_nonneg_left (hA i) (norm_nonneg s)

omit [DecidableEq ι] [DecidableEq κ] in
lemma tilted_weighted_rows (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ)
    {η R S t : ℝ} (ht : 0≤t) (hH : WeightedRows H η R)
    (hC : WeightedRows (C.conjTranspose*C) η S) :
    WeightedRows (tiltedPrecision H C t) η (R+t*S) := by
  have h:=weightedRows_add hH (weightedRows_smul _ (-(t:ℂ)) hC)
  simpa only [tiltedPrecision,sub_eq_add_neg,neg_smul,norm_neg,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht] using h

omit [DecidableEq ι] [DecidableEq κ] [PseudoMetricSpace ι] in
lemma tilted_lower (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ)
    {γ t : ℝ} (ht : 0≤t) (ht1 : t<1)
    (hlo : ∀v,γ*(∑i,‖v i‖^2)≤quadratic H v)
    (hC : ∀v,(∑i,‖(C*ᵥv) i‖^2)≤quadratic H v) (v : ι→ℂ) :
    (1-t)*γ*(∑i,‖v i‖^2)≤quadratic (tiltedPrecision H C t) v := by
  rw [tiltedPrecision_quadratic]
  have h1:=mul_le_mul_of_nonneg_left (hC v) ht
  have h2:=mul_le_mul_of_nonneg_left (hlo v) (sub_nonneg.mpr ht1.le)
  nlinarith only [h1,h2]

omit [DecidableEq ι] [DecidableEq κ] [PseudoMetricSpace ι] in
lemma tilted_upper (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ)
    {M t : ℝ} (ht : 0≤t)
    (hhi : ∀v,quadratic H v≤M*(∑i,‖v i‖^2)) (v : ι→ℂ) :
    quadratic (tiltedPrecision H C t) v≤M*(∑i,‖v i‖^2) := by
  rw [tiltedPrecision_quadratic]
  have hp : 0≤t*(∑i,‖(C*ᵥv) i‖^2) := mul_nonneg ht (sum_nonneg (fun _ _=>sq_nonneg _))
  linarith only [hhi v,hp]

omit [DecidableEq κ] in
theorem tilted_inverse_exponential (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ)
    (hH : H.PosDef) {γ M η R S t : ℝ} (hγ : 0<γ) (hM : γ<M)
    (hη : 0≤η) (hR : 0≤R) (hS : 0≤S) (ht : 0≤t) (ht1 : t<1)
    (hlo : ∀v,γ*(∑i,‖v i‖^2)≤quadratic H v)
    (hhi : ∀v,quadratic H v≤M*(∑i,‖v i‖^2))
    (hC : ∀v,(∑i,‖(C*ᵥv) i‖^2)≤quadratic H v)
    (hwH : WeightedRows H η R) (hwC : WeightedRows (C.conjTranspose*C) η S) (i j : ι) :
    ‖(tiltedPrecision H C t)⁻¹ i j‖≤(2/((1-t)*γ))*
      Real.exp (-inverseDecayRate ((1-t)*γ) M η (R+t*S)*dist i j) := by
  apply inverse_entry_exponential _ (tiltedPrecision_posDef H C hH hC ht ht1)
    (mul_pos (sub_pos.mpr ht1) hγ) _ hη (by positivity)
    (tilted_lower H C ht ht1 hlo hC) (tilted_upper H C ht hhi)
    (tilted_weighted_rows H C ht hwH hwC)
  have h : (1-t)*γ≤γ := by nlinarith only [mul_nonneg ht hγ.le]
  exact h.trans_lt hM

omit [DecidableEq κ] [PseudoMetricSpace ι] in
lemma inverse_tilt_difference (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ) (t : ℝ)
    (hH : H.PosDef) (hT : (tiltedPrecision H C t).PosDef) :
    (tiltedPrecision H C t)⁻¹-H⁻¹=
      (t:ℂ) • (H⁻¹*(C.conjTranspose*C)*(tiltedPrecision H C t)⁻¹) := by
  have hh : H⁻¹*H=1:=Matrix.nonsing_inv_mul H ((Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit)
  have hth : tiltedPrecision H C t*(tiltedPrecision H C t)⁻¹=1:=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hT.isUnit)
  calc
    _=H⁻¹*(H-tiltedPrecision H C t)*(tiltedPrecision H C t)⁻¹ := by
      rw [Matrix.mul_sub,Matrix.sub_mul,hh,Matrix.one_mul,Matrix.mul_assoc,hth,Matrix.mul_one]
    _=_:=by
      rw [tiltedPrecision,sub_sub_cancel,Matrix.mul_smul,Matrix.smul_mul]

end TiltedBounds


section SchurBounds
variable {ι κ τ X : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype τ] [DecidableEq τ] [PseudoMetricSpace X]

omit [DecidableEq κ] [Fintype τ] in
lemma schur_source_factorization (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ)
    (Q : Matrix τ ι ℂ) (α t : ℝ) (hH : H.PosDef) (hT : (tiltedPrecision H C t).PosDef) :
    ((α:ℂ) • (1 : Matrix τ τ ℂ)-(α:ℂ)^2 • (Q*H⁻¹*Q.conjTranspose))-
      ((α:ℂ) • (1 : Matrix τ τ ℂ)-(α:ℂ)^2 • (Q*(tiltedPrecision H C t)⁻¹*Q.conjTranspose))=
    ((α^2*t:ℝ):ℂ) •
      ((C*H⁻¹*Q.conjTranspose).conjTranspose*(C*(tiltedPrecision H C t)⁻¹*Q.conjTranspose)) := by
  calc
    _=(α:ℂ)^2 • (Q*((tiltedPrecision H C t)⁻¹-H⁻¹)*Q.conjTranspose) := by
      simp only [Matrix.mul_sub,Matrix.sub_mul,smul_sub]
      abel
    _=(α:ℂ)^2 • ((t:ℂ) • (Q*H⁻¹*(C.conjTranspose*C)*(tiltedPrecision H C t)⁻¹*Q.conjTranspose)) := by
      rw [inverse_tilt_difference H C t hH hT]
      simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc]
    _=_:=by
      simp only [smul_smul,Complex.ofReal_mul,Complex.ofReal_pow,Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose,hH.inv.isHermitian.eq,Matrix.mul_assoc]

omit [DecidableEq κ] in
theorem schur_source_spatial_total (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ)
    (Q : Matrix τ ι ℂ) (α : ℝ) (hH : H.PosDef) {t : ℝ} (ht : 0≤t)
    (hT : (tiltedPrecision H C t).PosDef) (x : ι→X) (y : τ→X) (a : κ→X)
    {η R K L B : ℝ} (hη : 0≤η) (hK : 0≤K) (hL : 0≤L) (hB : 0≤B) (hR : 0≤R)
    (hC : ∀r,∑i,Real.exp (η*dist (a r) (x i))*‖C r i‖≤R)
    (hI : ∀i,∑k,Real.exp (η*dist (x i) (x k))*‖H⁻¹ i k‖≤K)
    (hJ : ∀i,∑k,Real.exp (η*dist (x i) (x k))*‖(tiltedPrecision H C t)⁻¹ i k‖≤L)
    (hQ : ∀i,∑e,Real.exp (η*dist (x i) (y e))*‖Q.conjTranspose i e‖≤B) :
    (∑e,∑f,Real.exp (η*dist (y e) (y f))*
      ‖(((α:ℂ) • (1 : Matrix τ τ ℂ)-(α:ℂ)^2 • (Q*H⁻¹*Q.conjTranspose))-
        ((α:ℂ) • (1 : Matrix τ τ ℂ)-(α:ℂ)^2 • (Q*(tiltedPrecision H C t)⁻¹*Q.conjTranspose))) e f‖)≤
      α^2*t*(Fintype.card κ:ℝ)*R^2*K*L*B^2 := by
  have hU:=rectangular_weighted_mul a x y (C*H⁻¹) Q.conjTranspose hη hB
    (rectangular_weighted_mul a x x C H⁻¹ hη hK hC hI) hQ
  have hV:=rectangular_weighted_mul a x y (C*(tiltedPrecision H C t)⁻¹) Q.conjTranspose hη hB
    (rectangular_weighted_mul a x x C (tiltedPrecision H C t)⁻¹ hη hL hC hJ) hQ
  have ho:=outer_weighted_total y a (C*H⁻¹*Q.conjTranspose)
    (C*(tiltedPrecision H C t)⁻¹*Q.conjTranspose) hη (by positivity) hU hV
  rw [schur_source_factorization H C Q α t hH hT]
  simp only [Matrix.smul_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (sq_nonneg α) ht)]
  calc
    _=(α^2*t)*(∑e,∑f,Real.exp (η*dist (y e) (y f))*
        ‖((C*H⁻¹*Q.conjTranspose).conjTranspose*(C*(tiltedPrecision H C t)⁻¹*Q.conjTranspose)) e f‖) := by
      simp only [mul_sum]
      apply sum_congr rfl
      intro e _
      apply sum_congr rfl
      intro f _
      ring
    _≤(α^2*t)*((Fintype.card κ:ℝ)*(R*K*B)*(R*L*B)) :=
      mul_le_mul_of_nonneg_left ho (mul_nonneg (sq_nonneg α) ht)
    _=_:=by ring

end SchurBounds


section SourceBounds
variable {ι κ τ X : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype τ] [DecidableEq τ]

lemma source_woodbury_rows (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ)
    (hH : H.PosDef) (hC : ∀v,(∑i,‖(C*ᵥv) i‖^2)≤quadratic H v)
    {t : ℝ} (ht : 0≤t) (ht1 : t<1) :
    C*(tiltedPrecision H C t)⁻¹=(sourcePrecision H C t)⁻¹*(C*H⁻¹) := by
  have hT:=tiltedPrecision_posDef H C hH hC ht ht1
  have hR:=sourcePrecision_posDef H C hH hC ht ht1
  have hd:=congrArg (fun A : Matrix ι ι ℂ=>C*A) (inverse_tilt_difference H C t hH hT)
  simp only [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_assoc] at hd
  have he : sourcePrecision H C t*(C*(tiltedPrecision H C t)⁻¹)=C*H⁻¹ := by
    simp only [sourcePrecision,sourceCovariance,Matrix.sub_mul,Matrix.one_mul,Matrix.smul_mul,
      Matrix.mul_assoc]
    rw [←hd]
    abel
  have hi : (sourcePrecision H C t)⁻¹*sourcePrecision H C t=1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hR.isUnit)
  calc
    _=(sourcePrecision H C t)⁻¹*(sourcePrecision H C t*(C*(tiltedPrecision H C t)⁻¹)) := by
      rw [←Matrix.mul_assoc,hi,Matrix.one_mul]
    _=_:=by rw [he]

omit [Fintype τ] in
lemma schur_source_precision_factorization (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ)
    (Q : Matrix τ ι ℂ) (α : ℝ) (hH : H.PosDef)
    (hC : ∀v,(∑i,‖(C*ᵥv) i‖^2)≤quadratic H v)
    {t : ℝ} (ht : 0≤t) (ht1 : t<1) :
    ((α:ℂ) • (1 : Matrix τ τ ℂ)-(α:ℂ)^2 • (Q*H⁻¹*Q.conjTranspose))-
      ((α:ℂ) • (1 : Matrix τ τ ℂ)-(α:ℂ)^2 • (Q*(tiltedPrecision H C t)⁻¹*Q.conjTranspose))=
      ((α^2*t:ℝ):ℂ) • ((C*H⁻¹*Q.conjTranspose).conjTranspose*
        (sourcePrecision H C t)⁻¹*(C*H⁻¹*Q.conjTranspose)) := by
  rw [schur_source_factorization H C Q α t hH (tiltedPrecision_posDef H C hH hC ht ht1),
    source_woodbury_rows H C hH hC ht ht1]
  simp only [Matrix.mul_assoc]

variable [PseudoMetricSpace X]

theorem schur_source_precision_spatial_total (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ)
    (Q : Matrix τ ι ℂ) (α : ℝ) (hH : H.PosDef)
    (hC0 : ∀v,(∑i,‖(C*ᵥv) i‖^2)≤quadratic H v)
    {t : ℝ} (ht : 0≤t) (ht1 : t<1) (x : ι→X) (y : τ→X) (a : κ→X)
    {η R K L B : ℝ} (hη : 0≤η) (hK : 0≤K) (hL : 0≤L) (hB : 0≤B) (hR : 0≤R)
    (hC : ∀r,∑i,Real.exp (η*dist (a r) (x i))*‖C r i‖≤R)
    (hI : ∀i,∑k,Real.exp (η*dist (x i) (x k))*‖H⁻¹ i k‖≤K)
    (hS : ∀r,∑s,Real.exp (η*dist (a r) (a s))*‖(sourcePrecision H C t)⁻¹ r s‖≤L)
    (hQ : ∀i,∑e,Real.exp (η*dist (x i) (y e))*‖Q.conjTranspose i e‖≤B) :
    (∑e,∑f,Real.exp (η*dist (y e) (y f))*
      ‖(((α:ℂ) • (1 : Matrix τ τ ℂ)-(α:ℂ)^2 • (Q*H⁻¹*Q.conjTranspose))-
        ((α:ℂ) • (1 : Matrix τ τ ℂ)-(α:ℂ)^2 • (Q*(tiltedPrecision H C t)⁻¹*Q.conjTranspose))) e f‖)≤
      α^2*t*(Fintype.card κ:ℝ)*R^2*K^2*B^2*L := by
  have hU:=rectangular_weighted_mul a x y (C*H⁻¹) Q.conjTranspose hη hB
    (rectangular_weighted_mul a x x C H⁻¹ hη hK hC hI) hQ
  have hV:=rectangular_weighted_mul a a y (sourcePrecision H C t)⁻¹
    (C*H⁻¹*Q.conjTranspose) hη (by positivity : 0≤R*K*B) hS hU
  have ho:=outer_weighted_total y a (C*H⁻¹*Q.conjTranspose)
    ((sourcePrecision H C t)⁻¹*(C*H⁻¹*Q.conjTranspose)) hη (by positivity : 0≤L*(R*K*B)) hU hV
  rw [schur_source_precision_factorization H C Q α hH hC0 ht ht1]
  simp only [Matrix.smul_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (sq_nonneg α) ht),Matrix.mul_assoc]
  calc
    _=(α^2*t)*(∑e,∑f,Real.exp (η*dist (y e) (y f))*
        ‖((C*H⁻¹*Q.conjTranspose).conjTranspose*
          ((sourcePrecision H C t)⁻¹*(C*H⁻¹*Q.conjTranspose))) e f‖) := by
      simp only [mul_sum]
      apply sum_congr rfl
      intro e _
      apply sum_congr rfl
      intro f _
      simp only [Matrix.mul_assoc]
      ring
    _≤(α^2*t)*((Fintype.card κ:ℝ)*(R*K*B)*(L*(R*K*B))) :=
      mul_le_mul_of_nonneg_left ho (mul_nonneg (sq_nonneg α) ht)
    _=_:=by ring

lemma decayFraction_ge_quarter {t A : ℝ} (ht : 0<t) (ht1 : t<1)
    (hA : 1≤A) (hprod : t*A≤1) : (1/4:ℝ)≤decayFraction t A := by
  have hl:=Real.log_neg ht ht1
  have hA0 : 0<A:=lt_of_lt_of_le zero_lt_one hA
  have hla:=Real.log_nonneg hA
  have ha : A≤1/t := (le_div_iff₀ ht).mpr (by simpa only [mul_comm] using hprod)
  have hh:=Real.log_le_log hA0 ha
  rw [Real.log_div one_ne_zero ht.ne',Real.log_one,zero_sub] at hh
  unfold decayFraction
  apply (le_div_iff₀ (by linarith only [hl,hla] : 0<2*(Real.log A-Real.log t))).mpr
  linarith only [hh]

end SourceBounds

section Center
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq ι] [DecidableEq κ] in
theorem sum_norm_mulVec_le (A : Matrix ι κ ℂ) (v : κ→ℂ) {B : ℝ}
    (hA : ∀r,∑i,‖A i r‖≤B) :
    (∑i,‖(A*ᵥv) i‖)≤B*∑r,‖v r‖ := by
  calc
    _≤∑i,∑r,‖A i r‖*‖v r‖:=sum_le_sum (fun i _=>by
      simpa only [Matrix.mulVec,dotProduct,norm_mul] using norm_sum_le univ (fun r=>A i r*v r))
    _=∑r,(∑i,‖A i r‖)*‖v r‖:=by rw [sum_comm];simp only [sum_mul]
    _≤∑r,B*‖v r‖:=sum_le_sum (fun r _=>mul_le_mul_of_nonneg_right (hA r) (norm_nonneg _))
    _=B*∑r,‖v r‖:=(mul_sum ..).symm

theorem source_woodbury_columns (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ)
    (hH : H.PosDef) (hC : ∀v,(∑r,‖(C*ᵥv) r‖^2)≤quadratic H v)
    {t : ℝ} (ht : 0≤t) (ht1 : t<1) :
    (tiltedPrecision H C t)⁻¹*C.conjTranspose=
      H⁻¹*C.conjTranspose*(sourcePrecision H C t)⁻¹ := by
  have hh:=congrArg Matrix.conjTranspose (source_woodbury_rows H C hH hC ht ht1)
  have hT:=(tiltedPrecision_posDef H C hH hC ht ht1).isHermitian.inv.eq
  have hS:=(sourcePrecision_posDef H C hH hC ht ht1).isHermitian.inv.eq
  simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    hT,hS,hH.isHermitian.inv.eq,Matrix.mul_assoc] using hh

theorem shiftedCenter_l1_le (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ)
    (hH : H.PosDef) (hC : ∀v,(∑r,‖(C*ᵥv) r‖^2)≤quadratic H v)
    {t B L : ℝ} (ht : 0≤t) (ht1 : t<1) (hB : 0≤B)
    (hA : ∀r,∑i,‖(H⁻¹*C.conjTranspose) i r‖≤B)
    (hS : ∀r,∑s,‖(sourcePrecision H C t)⁻¹ r s‖≤L) (m : ι→ℂ) :
    (∑i,‖shiftedCenter H C t m i‖)≤t*(B*L)*∑r,‖(C*ᵥm) r‖ := by
  have hSi:=(sourcePrecision_posDef H C hH hC ht ht1).isHermitian.inv
  have hSc (s : κ) : (∑r,‖(sourcePrecision H C t)⁻¹ r s‖)≤L := by
    have he (r : κ) : ‖(sourcePrecision H C t)⁻¹ r s‖=‖(sourcePrecision H C t)⁻¹ s r‖ := by
      have hh:=congrFun (congrFun hSi.eq s) r
      have hh':=congrArg norm hh
      simpa only [Matrix.conjTranspose_apply,norm_star] using hh'
    simpa only [he] using hS s
  have hA':=sum_norm_mulVec_le (H⁻¹*C.conjTranspose) ((sourcePrecision H C t)⁻¹*ᵥ(C*ᵥm)) hA
  have hS':=sum_norm_mulVec_le ((sourcePrecision H C t)⁻¹) (C*ᵥm) hSc
  have he : shiftedCenter H C t m=(t:ℂ) •
      ((H⁻¹*C.conjTranspose)*ᵥ((sourcePrecision H C t)⁻¹*ᵥ(C*ᵥm))) := by
    simp only [shiftedCenter,sourceVector]
    congr 1
    calc
      _=((tiltedPrecision H C t)⁻¹*C.conjTranspose)*ᵥ(C*ᵥm):=
        Matrix.mulVec_mulVec (C*ᵥm) _ _
      _=(H⁻¹*C.conjTranspose*(sourcePrecision H C t)⁻¹)*ᵥ(C*ᵥm):=by
        rw [source_woodbury_columns H C hH hC ht ht1]
      _=_:=(Matrix.mulVec_mulVec (C*ᵥm) _ _).symm
  rw [he]
  simp only [Pi.smul_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht,←mul_sum]
  exact (mul_le_mul_of_nonneg_left hA' ht).trans (by
    have hh:=mul_le_mul_of_nonneg_left hS' (mul_nonneg ht hB)
    simpa only [mul_assoc] using hh)

end Center

end Mettapedia.ProbabilityTheory.GaussianQuadraticSourceLocality
