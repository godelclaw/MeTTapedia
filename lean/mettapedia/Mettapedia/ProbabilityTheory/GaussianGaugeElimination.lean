import Mathlib.LinearAlgebra.Matrix.Invertible
import Mettapedia.ProbabilityTheory.GaussianQuadraticElimination

/-!
# Gaussian elimination with explicit gauge coordinates

Finite complex Gaussian identities for a smoothed linear constraint. The
augmented determinant retains the coarse gauge Schur factor. The quotient
formula requires an explicit coordinate map, its unit Jacobian, and its fine
and source transport identities. No gauge zero mode is inverted implicitly.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
noncomputable section
open Finset
open scoped Classical Matrix ComplexOrder
namespace Mettapedia.ProbabilityTheory.GaussianGaugeElimination
variable {ι κ ρ : Type*} [Fintype ι] [Fintype κ] [Fintype ρ]
variable [DecidableEq ι] [DecidableEq κ] [DecidableEq ρ]

def conditional (A : Matrix ι ι ℂ) (Q : Matrix κ ι ℂ) (a : ℂ) : Matrix ι ι ℂ :=
  A+a • (Q.conjTranspose*Q)

def covariance (A : Matrix ι ι ℂ) (Q : Matrix κ ι ℂ) (a : ℂ) : Matrix κ κ ℂ :=
  a⁻¹ • 1+Q*A⁻¹*Q.conjTranspose

def precision (A : Matrix ι ι ℂ) (Q : Matrix κ ι ℂ) (a : ℂ) : Matrix κ κ ℂ :=
  a • 1-a^2 • (Q*(conditional A Q a)⁻¹*Q.conjTranspose)

lemma diagonal_inverse (w : ι → ℂ) (hw : ∀e,w e≠0) :
    (Matrix.diagonal w)⁻¹=Matrix.diagonal (fun e=>(w e)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 1
  congr 1
  funext e
  exact mul_inv_cancel₀ (hw e)


lemma scalar_one_unit {a : ℂ} (ha : a≠0) : IsUnit (a • (1 : Matrix κ κ ℂ)) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [Matrix.det_smul,Matrix.det_one,mul_one]
  exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ ha)

lemma scalar_one_inverse {a : ℂ} (ha : a≠0) : (a • (1 : Matrix κ κ ℂ))⁻¹=a⁻¹ • 1 := by
  apply Matrix.inv_eq_right_inv
  simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,smul_smul,inv_mul_cancel₀ ha,one_smul]

/-- Exact inverse covariance after Gaussian smoothing. Only the stated
conditional matrices are inverted, with no gauge zero mode inverted. -/
lemma covariance_inverse (A : Matrix ι ι ℂ) (Q : Matrix κ ι ℂ) {a : ℂ}
    (ha : a≠0) (hA : IsUnit A) (hH : IsUnit (conditional A Q a)) :
    (covariance A Q a)⁻¹=precision A Q a := by
  have h0:=scalar_one_unit (κ:=κ) (inv_ne_zero ha)
  have hi : IsUnit A⁻¹:=Matrix.isUnit_nonsing_inv_iff.mpr hA
  have hAi: A⁻¹⁻¹=A:=Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hA)
  have hB : IsUnit (A⁻¹⁻¹+Q.conjTranspose*(a⁻¹ • (1 : Matrix κ κ ℂ))⁻¹*Q) := by
    simpa only [hAi,scalar_one_inverse (inv_ne_zero ha),inv_inv,Matrix.mul_smul,
      Matrix.mul_one,Matrix.smul_mul,conditional] using hH
  have h:=Matrix.add_mul_mul_inv_eq_sub (a⁻¹ • (1 : Matrix κ κ ℂ)) Q A⁻¹ Q.conjTranspose h0 hi hB
  simpa only [covariance,precision,hAi,scalar_one_inverse (inv_ne_zero ha),inv_inv,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,smul_smul,pow_two,conditional] using h

lemma conditional_det (A : Matrix ι ι ℂ) (Q : Matrix κ ι ℂ) {a : ℂ}
    (ha : a≠0) (hA : IsUnit A) :
    (conditional A Q a).det=A.det*a^(Fintype.card κ)*(covariance A Q a).det := by
  have h:=Matrix.det_add_mul (a • Q.conjTranspose) Q ((Matrix.isUnit_iff_isUnit_det _).mp hA)
  have he : 1+Q*A⁻¹*(a • Q.conjTranspose)=a • covariance A Q a := by
    simp only [covariance,smul_add,smul_smul,mul_inv_cancel₀ ha,one_smul,Matrix.mul_smul]
  rw [he,Matrix.det_smul] at h
  simpa only [conditional,Matrix.smul_mul,mul_assoc] using h

def augmented (A : Matrix ι ι ℂ) (Q : Matrix κ ι ℂ) (R : Matrix κ ρ ℂ) (a : ℂ) :
    Matrix (ι ⊕ ρ) (ι ⊕ ρ) ℂ :=
  Matrix.fromBlocks (conditional A Q a) (a • (Q.conjTranspose*R))
    (a • (R.conjTranspose*Q)) (a • (R.conjTranspose*R))

/-- The remaining coarse gauge variable is integrated explicitly. Its Schur
factor is retained together with every fine conditional determinant. -/
theorem augmented_det (A : Matrix ι ι ℂ) (Q : Matrix κ ι ℂ) (R : Matrix κ ρ ℂ) {a : ℂ}
    (ha : a≠0) (hA : IsUnit A) (hH : IsUnit (conditional A Q a)) :
    (augmented A Q R a).det=
      A.det*a^(Fintype.card κ)*(covariance A Q a).det*
        (R.conjTranspose*(covariance A Q a)⁻¹*R).det := by
  letI := hH.invertible
  have he : a • (R.conjTranspose*R)-
      (a • (R.conjTranspose*Q))*(conditional A Q a)⁻¹*(a • (Q.conjTranspose*R))=
      R.conjTranspose*precision A Q a*R := by
    simp only [precision,Matrix.mul_sub,Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.one_mul,Matrix.mul_one,smul_smul,pow_two,Matrix.mul_assoc]
  unfold augmented
  rw [Matrix.det_fromBlocks₁₁]
  simp only [Matrix.invOf_eq_nonsing_inv]
  rw [he,←covariance_inverse A Q ha hA hH,conditional_det A Q ha hA]

lemma completed_square_det (A : Matrix ι ι ℂ) (L : Matrix κ κ ℂ)
    (E : Matrix κ ι ℂ) (hL : IsUnit L) :
    (Matrix.fromBlocks (A+E.conjTranspose*L*E) (E.conjTranspose*L) (L*E) L).det=L.det*A.det := by
  let _:=hL.invertible
  rw [Matrix.det_fromBlocks₂₂]
  simp only [Matrix.invOf_eq_nonsing_inv]
  have hc : E.conjTranspose*L*L⁻¹*(L*E)=E.conjTranspose*L*E := by
    rw [Matrix.mul_assoc E.conjTranspose L L⁻¹,
      Matrix.mul_nonsing_inv L ((Matrix.isUnit_iff_isUnit_det _).mp hL),Matrix.mul_one,Matrix.mul_assoc]
  rw [hc,add_sub_cancel_right]

lemma volume_preserving_congruence_det (M S : Matrix ι ι ℂ)
    (hS : ‖S.det‖=1) : (S.conjTranspose*M*S).det=M.det := by
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_conjTranspose]
  have hu : star S.det*S.det=1 := by
    rw [Complex.star_def,Complex.conj_mul',hS];norm_num
  calc
    _=(star S.det*S.det)*M.det:=by rw [Complex.star_def];ring
    _=M.det:=by rw [hu,one_mul]

lemma rectangular_congruence_det (M : Matrix ι ι ℂ) (S : Matrix ι κ ℂ)
    (e : κ ≃ ι) (hS : ‖(S.submatrix e id).det‖=1) :
    (S.conjTranspose*M*S).det=M.det := by
  have h:=volume_preserving_congruence_det (M.submatrix e e) (S.submatrix e id) hS
  rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,
    Matrix.submatrix_id_id,Matrix.det_submatrix_equiv_self] at h
  exact h

lemma unit_of_norm_det (P : Matrix κ κ ℂ) (hP : ‖P.det‖=1) : IsUnit P := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply isUnit_iff_ne_zero.mpr
  apply norm_ne_zero_iff.mp
  rw [hP]
  norm_num

lemma inverse_congruence (L P : Matrix κ κ ℂ) (hP : IsUnit P) :
    P*(P.conjTranspose*L*P)⁻¹*P.conjTranspose=L⁻¹ := by
  have hps : IsUnit P.conjTranspose:=(Matrix.isUnit_conjTranspose P).mpr hP
  rw [Matrix.mul_inv_rev,Matrix.mul_inv_rev]
  calc
    _=(P*P⁻¹)*L⁻¹*(P.conjTranspose⁻¹*P.conjTranspose):=by noncomm_ring
    _=L⁻¹:=by
      rw [Matrix.mul_nonsing_inv P ((Matrix.isUnit_iff_isUnit_det _).mp hP),
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hps),Matrix.one_mul,Matrix.mul_one]

lemma gauge_completion_det (A : Matrix ι ι ℂ) (L P : Matrix κ κ ℂ)
    (B : Matrix ι κ ℂ) (C : Matrix κ ι ℂ) (hL : IsUnit L) (hP : ‖P.det‖=1) :
    (Matrix.fromBlocks (A+B*L⁻¹*C) (B*P) (P.conjTranspose*C)
      (P.conjTranspose*L*P)).det=L.det*A.det := by
  have hp:=unit_of_norm_det P hP
  have hps : IsUnit P.conjTranspose:=(Matrix.isUnit_conjTranspose P).mpr hp
  have hlp : IsUnit (P.conjTranspose*L*P):=(hps.mul hL).mul hp
  let _:=hlp.invertible
  have hi:=inverse_congruence L P hp
  have hc : B*P*(P.conjTranspose*L*P)⁻¹*(P.conjTranspose*C)=B*L⁻¹*C := by
    calc
      _=B*(P*(P.conjTranspose*L*P)⁻¹*P.conjTranspose)*C:=by simp only [Matrix.mul_assoc]
      _=_:=by rw [hi]
  rw [Matrix.det_fromBlocks₂₂]
  simp only [Matrix.invOf_eq_nonsing_inv]
  rw [hc,add_sub_cancel_right,volume_preserving_congruence_det L P hP]

variable {ν γ : Type*} [Fintype ν] [Fintype γ] [DecidableEq ν] [DecidableEq γ]
open GaussianSchurComplement

/-- The fine Feynman form with exactly its scalar gauge completion removed. -/
def gaugePrecision (W : Matrix ι ι ℂ) (G : Matrix ι γ ℂ) : Matrix ι ι ℂ :=
  W-W*G*(G.conjTranspose*W*G)⁻¹*G.conjTranspose*W

lemma augmented_congruence (W : Matrix ι ι ℂ) (Q : Matrix κ ι ℂ) (R : Matrix κ ρ ℂ)
    (a : ℂ) (S : Matrix (ι ⊕ ρ) (ν ⊕ γ) ℂ) (E : Matrix ι ν ℂ) (G : Matrix ι γ ℂ)
    (B : Matrix κ ν ℂ) (hFine : S.submatrix Sum.inl id=join E G)
    (hSource : join Q R*S=join B 0) :
    S.conjTranspose*augmented W Q R a*S=
      Matrix.fromBlocks (E.conjTranspose*W*E+a • (B.conjTranspose*B))
        (E.conjTranspose*W*G) (G.conjTranspose*W*E) (G.conjTranspose*W*G) := by
  let Fproj : Matrix ι (ι ⊕ ρ) ℂ:=join 1 0
  let T : Matrix κ (ι ⊕ ρ) ℂ:=join Q R
  have hFproj : Fproj*S=S.submatrix Sum.inl id := by
    ext i j
    simp [Fproj,join,Matrix.mul_apply,Fintype.sum_sum_type,Matrix.one_apply]
  have hbase : Fproj.conjTranspose*W*Fproj=Matrix.fromBlocks W 0 0 0 := by
    dsimp only [Fproj]
    rw [join_conjTranspose,stack_mul,stack_mul_join]
    simp only [Matrix.conjTranspose_one,Matrix.conjTranspose_zero,Matrix.one_mul,Matrix.mul_one,
      Matrix.zero_mul,Matrix.mul_zero]
  have hsrc : T.conjTranspose*T=Matrix.fromBlocks (Q.conjTranspose*Q) (Q.conjTranspose*R)
      (R.conjTranspose*Q) (R.conjTranspose*R) := by
    dsimp only [T]
    rw [join_conjTranspose,stack_mul_join]
  have haug : augmented W Q R a=Fproj.conjTranspose*W*Fproj+a • (T.conjTranspose*T) := by
    rw [hbase,hsrc,Matrix.fromBlocks_smul,Matrix.fromBlocks_add]
    simp only [smul_zero,zero_add]
    rfl
  have hf : S.conjTranspose*(Fproj.conjTranspose*W*Fproj)*S=(Fproj*S).conjTranspose*W*(Fproj*S) := by
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hs : S.conjTranspose*(T.conjTranspose*T)*S=(T*S).conjTranspose*(T*S) := by
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hfg : (join E G).conjTranspose*W*join E G=
      Matrix.fromBlocks (E.conjTranspose*W*E) (E.conjTranspose*W*G)
        (G.conjTranspose*W*E) (G.conjTranspose*W*G) := by
    rw [join_conjTranspose,stack_mul,stack_mul_join]
  have hsg : (join B (0 : Matrix κ γ ℂ)).conjTranspose*join B (0 : Matrix κ γ ℂ)=
      Matrix.fromBlocks (B.conjTranspose*B) 0 0 0 := by
    rw [join_conjTranspose,stack_mul_join]
    simp only [Matrix.conjTranspose_zero,Matrix.zero_mul,Matrix.mul_zero]
  rw [haug,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,hf,hs,hFproj,hFine,hSource,
    hfg,hsg,Matrix.fromBlocks_smul,Matrix.fromBlocks_add]
  simp only [smul_zero,add_zero]

/-- An exact gauge-quotient determinant, with the actual coordinate Jacobian
and both transport identities explicit. The final coarse gauge Schur factor
is retained. No positivity or uniformity is inferred from this algebra. -/
theorem quotient_det (W : Matrix ι ι ℂ) (Q : Matrix κ ι ℂ) (R : Matrix κ ρ ℂ)
    {a : ℂ} (ha : a≠0) (S : Matrix (ι ⊕ ρ) (ν ⊕ γ) ℂ)
    (E : Matrix ι ν ℂ) (G : Matrix ι γ ℂ) (B : Matrix κ ν ℂ)
    (e : (ν ⊕ γ) ≃ (ι ⊕ ρ)) (hS : ‖(S.submatrix e id).det‖=1)
    (hFine : S.submatrix Sum.inl id=join E G) (hSource : join Q R*S=join B 0)
    (hW : IsUnit W) (hH : IsUnit (conditional W Q a))
    (hG : IsUnit (G.conjTranspose*W*G)) :
    (G.conjTranspose*W*G).det*
      (E.conjTranspose*gaugePrecision W G*E+a • (B.conjTranspose*B)).det=
      W.det*a^(Fintype.card κ)*(covariance W Q a).det*
        (R.conjTranspose*(covariance W Q a)⁻¹*R).det := by
  let _:=hG.invertible
  have h:=congrArg Matrix.det (augmented_congruence W Q R a S E G B hFine hSource)
  rw [rectangular_congruence_det _ S e hS,Matrix.det_fromBlocks₂₂] at h
  simp only [Matrix.invOf_eq_nonsing_inv] at h
  have he : E.conjTranspose*W*E+a • (B.conjTranspose*B)-
      E.conjTranspose*W*G*(G.conjTranspose*W*G)⁻¹*(G.conjTranspose*W*E)=
      E.conjTranspose*gaugePrecision W G*E+a • (B.conjTranspose*B) := by
    simp only [gaugePrecision,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
    abel
  rw [he] at h
  exact h.symm.trans (augmented_det W Q R ha hW hH)


/-- Inversion of a unitary congruence, including singular middle matrices. -/
lemma unitary_congruence_inverse (A U : Matrix ι ι ℂ) (hU : U.conjTranspose*U=1) :
    (U*A*U.conjTranspose)⁻¹=U*A⁻¹*U.conjTranspose := by
  have h1 : U⁻¹=U.conjTranspose:=Matrix.inv_eq_left_inv hU
  have h2 : U.conjTranspose⁻¹=U:=Matrix.inv_eq_right_inv hU
  rw [Matrix.mul_inv_rev,Matrix.mul_inv_rev,h1,h2]
  simp only [Matrix.mul_assoc]

/-- A change of scalar gauge basis cancels inside the physical precision. -/
lemma gaugePrecision_basis (W : Matrix ι ι ℂ) (G : Matrix ι γ ℂ)
    (P : Matrix γ γ ℂ) (hP : IsUnit P) :
    gaugePrecision W (G*P)=gaugePrecision W G := by
  let L:=G.conjTranspose*W*G
  have he : (G*P).conjTranspose*W*(G*P)=P.conjTranspose*L*P := by
    rw [Matrix.conjTranspose_mul]
    simp only [L,Matrix.mul_assoc]
  have hi:=inverse_congruence L P hP
  unfold gaugePrecision
  rw [he,Matrix.conjTranspose_mul]
  apply congrArg (fun A => W - A)
  calc
    _=W*G*(P*(P.conjTranspose*L*P)⁻¹*P.conjTranspose)*G.conjTranspose*W:=by
      simp only [Matrix.mul_assoc]
    _=_:=by rw [hi]



lemma rectangular_inverse_congruence (L : Matrix γ γ ℂ) (P : Matrix γ κ ℂ)
    (e : κ ≃ γ) (hP : ‖(P.submatrix e id).det‖=1) :
    P*(P.conjTranspose*L*P)⁻¹*P.conjTranspose=L⁻¹ := by
  let Pr:=P.submatrix e id
  let Lr:=L.submatrix e e
  have hc : Pr.conjTranspose*Lr*Pr=P.conjTranspose*L*P := by
    dsimp only [Pr,Lr]
    rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,
      Matrix.submatrix_mul_equiv,Matrix.submatrix_id_id]
  have h:=inverse_congruence Lr Pr (unit_of_norm_det Pr hP)
  rw [hc] at h
  have he : (P*(P.conjTranspose*L*P)⁻¹*P.conjTranspose).submatrix e e=
      L⁻¹.submatrix e e := by
    rw [Matrix.submatrix_mul _ _ e (Equiv.refl κ) e (Equiv.refl κ).bijective]
    simp only [Equiv.coe_refl]
    rw [Matrix.submatrix_mul _ _ e (Equiv.refl κ) id (Equiv.refl κ).bijective]
    simp only [Equiv.coe_refl,Matrix.submatrix_id_id]
    rw [←Matrix.conjTranspose_submatrix]
    simpa only [Pr,Lr,Matrix.inv_submatrix_equiv] using h
  ext i j
  have h':=congrFun (congrFun he (e.symm i)) (e.symm j)
  simpa only [Matrix.submatrix_apply,Equiv.apply_symm_apply] using h'

lemma gaugePrecision_rectangular_basis (W : Matrix ι ι ℂ) (G : Matrix ι γ ℂ)
    (P : Matrix γ κ ℂ) (e : κ ≃ γ) (hP : ‖(P.submatrix e id).det‖=1) :
    gaugePrecision W (G*P)=gaugePrecision W G := by
  have he : (G*P).conjTranspose*W*(G*P)=P.conjTranspose*(G.conjTranspose*W*G)*P := by
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  unfold gaugePrecision
  rw [he,Matrix.conjTranspose_mul]
  apply congrArg (fun A => W - A)
  calc
    _=W*G*(P*(P.conjTranspose*(G.conjTranspose*W*G)*P)⁻¹*P.conjTranspose)*G.conjTranspose*W:=by
      simp only [Matrix.mul_assoc]
    _=_:=by rw [rectangular_inverse_congruence _ P e hP]

lemma gaugePrecision_unitary_left (W : Matrix ι ι ℂ) (G : Matrix ι γ ℂ)
    (U : Matrix ι ι ℂ) (hU : U.conjTranspose*U=1) :
    gaugePrecision (U*W*U.conjTranspose) (U*G)=U*gaugePrecision W G*U.conjTranspose := by
  have he : (U*G).conjTranspose*(U*W*U.conjTranspose)*(U*G)=G.conjTranspose*W*G := by
    calc
      _=G.conjTranspose*(U.conjTranspose*U)*W*(U.conjTranspose*U)*G:=by
        rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      _=_:=by simp only [hU,Matrix.mul_one,Matrix.one_mul]
  unfold gaugePrecision
  rw [he,Matrix.conjTranspose_mul]
  calc
    _=U*(W-W*(U.conjTranspose*U)*G*(G.conjTranspose*W*G)⁻¹*
        G.conjTranspose*(U.conjTranspose*U)*W)*U.conjTranspose:=by
      simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
    _=_:=by simp only [hU,Matrix.mul_one,Matrix.one_mul]



lemma join_mul_stack (A : Matrix ν ι ℂ) (B : Matrix ν κ ℂ)
    (C : Matrix ι γ ℂ) (D : Matrix κ γ ℂ) :
    join A B*stack C D=A*C+B*D := by
  ext i j
  simp only [Matrix.mul_apply,Fintype.sum_sum_type,join,stack,Sum.elim_inl,Sum.elim_inr,Matrix.add_apply]

lemma join_mul_fromBlocks (A : Matrix ν ι ℂ) (B : Matrix ν κ ℂ)
    (C : Matrix ι ι ℂ) (D : Matrix ι κ ℂ) (E : Matrix κ ι ℂ) (F : Matrix κ κ ℂ) :
    join A B*Matrix.fromBlocks C D E F=join (A*C+B*E) (A*D+B*F) := by
  ext i j
  cases j <;> simp only [Matrix.mul_apply,Fintype.sum_sum_type,join,Matrix.fromBlocks,
    Matrix.of_apply,Sum.elim_inl,Sum.elim_inr,Matrix.add_apply]

lemma inverse_block22_source (A : Matrix ι ι ℂ) (B : Matrix ι γ ℂ)
    (C : Matrix γ ι ℂ) (L : Matrix γ γ ℂ) (Q : Matrix κ ι ℂ)
    (hL : IsUnit L) (hS : IsUnit (A-B*L⁻¹*C)) :
    join Q (0 : Matrix κ γ ℂ)*(Matrix.fromBlocks A B C L)⁻¹*
      (join Q (0 : Matrix κ γ ℂ)).conjTranspose=Q*(A-B*L⁻¹*C)⁻¹*Q.conjTranspose := by
  let _:=hL.invertible
  have hSi : IsUnit (A-B*⅟L*C):=by simpa only [Matrix.invOf_eq_nonsing_inv] using hS
  let _:=hSi.invertible
  let _:=Matrix.fromBlocks₂₂Invertible A B C L
  rw [←Matrix.invOf_eq_nonsing_inv,Matrix.invOf_fromBlocks₂₂_eq]
  simp only [Matrix.invOf_eq_nonsing_inv]
  rw [join_mul_fromBlocks,join_conjTranspose,join_mul_stack]
  simp only [Matrix.zero_mul,Matrix.mul_zero,Matrix.conjTranspose_zero,zero_add,add_zero]


lemma inverse_fromBlocks11 (A : Matrix ι ι ℂ) (B : Matrix ι γ ℂ)
    (C : Matrix γ ι ℂ) (D : Matrix γ γ ℂ)
    (hA : IsUnit A) (hS : IsUnit (D-C*A⁻¹*B)) :
    (Matrix.fromBlocks A B C D)⁻¹=
      Matrix.fromBlocks (A⁻¹+A⁻¹*B*(D-C*A⁻¹*B)⁻¹*C*A⁻¹)
        (-(A⁻¹*B*(D-C*A⁻¹*B)⁻¹)) (-( (D-C*A⁻¹*B)⁻¹*C*A⁻¹)) (D-C*A⁻¹*B)⁻¹ := by
  letI : Invertible A:=hA.invertible
  have hSi : IsUnit (D-C*⅟A*B):=by simpa only [Matrix.invOf_eq_nonsing_inv] using hS
  letI : Invertible (D-C*⅟A*B):=hSi.invertible
  letI : Invertible (Matrix.fromBlocks A B C D):=Matrix.fromBlocks₁₁Invertible A B C D
  have h:=Matrix.invOf_fromBlocks₁₁_eq A B C D
  simpa only [Matrix.invOf_eq_nonsing_inv] using h


lemma source_schur_algebra (X : Matrix ι ι ℂ) (Q : Matrix κ ι ℂ)
    (R : Matrix κ γ ℂ) (Y : Matrix γ γ ℂ) (a : ℂ) :
    a • (1 : Matrix κ κ ℂ)-a^2 •
      (join Q R*Matrix.fromBlocks
        (X+X*(a • (Q.conjTranspose*R))*Y*(a • (R.conjTranspose*Q))*X)
        (-(X*(a • (Q.conjTranspose*R))*Y)) (-(Y*(a • (R.conjTranspose*Q))*X)) Y*
          (join Q R).conjTranspose)=
      (a • 1-a^2 • (Q*X*Q.conjTranspose))-
        (a • 1-a^2 • (Q*X*Q.conjTranspose))*R*Y*R.conjTranspose*
          (a • 1-a^2 • (Q*X*Q.conjTranspose)) := by
  rw [join_mul_fromBlocks,join_conjTranspose,join_mul_stack]
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_add,Matrix.add_mul,Matrix.mul_neg,
    Matrix.neg_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.one_mul,Matrix.mul_one,
    Matrix.mul_assoc]
  module

lemma augmented_source_precision (W : Matrix ι ι ℂ) (Q : Matrix κ ι ℂ)
    (R : Matrix κ γ ℂ) {a : ℂ} (ha : a≠0) (hW : IsUnit W)
    (hH : IsUnit (conditional W Q a))
    (hF : IsUnit (R.conjTranspose*(covariance W Q a)⁻¹*R)) :
    a • (1 : Matrix κ κ ℂ)-a^2 •
      (join Q R*(augmented W Q R a)⁻¹*(join Q R).conjTranspose)=
        gaugePrecision (covariance W Q a)⁻¹ R := by
  let H:=conditional W Q a
  let F:=R.conjTranspose*(covariance W Q a)⁻¹*R
  have he : a • (R.conjTranspose*R)-(a • (R.conjTranspose*Q))*H⁻¹*(a • (Q.conjTranspose*R))=F := by
    dsimp only [F]
    rw [covariance_inverse W Q ha hW hH]
    dsimp only [H,precision]
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.mul_one,Matrix.one_mul,smul_smul,pow_two,Matrix.mul_assoc]
  have hFi : IsUnit (a • (R.conjTranspose*R)-
      (a • (R.conjTranspose*Q))*H⁻¹*(a • (Q.conjTranspose*R))) := by
    rw [he]
    exact hF
  have hi:=inverse_fromBlocks11 H (a • (Q.conjTranspose*R))
    (a • (R.conjTranspose*Q)) (a • (R.conjTranspose*R)) hH hFi
  rw [he] at hi
  change (augmented W Q R a)⁻¹=_ at hi
  have hp : (covariance W Q a)⁻¹=a • (1 : Matrix κ κ ℂ)-a^2 • (Q*H⁻¹*Q.conjTranspose) :=
    covariance_inverse W Q ha hW hH
  rw [hi]
  change _=(covariance W Q a)⁻¹-(covariance W Q a)⁻¹*R*F⁻¹*R.conjTranspose*(covariance W Q a)⁻¹
  rw [hp]
  exact source_schur_algebra H⁻¹ Q R F⁻¹ a


/-- Source transport through the two exact elimination orders. This certifies
both the generated precision and the coordinate transport, rather than only
a determinant equality. -/
theorem quotient_precision (W : Matrix ι ι ℂ) (Q : Matrix κ ι ℂ) (R : Matrix κ ρ ℂ)
    {a : ℂ} (ha : a≠0) (S : Matrix (ι ⊕ ρ) (ν ⊕ γ) ℂ)
    (E : Matrix ι ν ℂ) (G : Matrix ι γ ℂ) (B : Matrix κ ν ℂ)
    (e : (ν ⊕ γ) ≃ (ι ⊕ ρ)) (hS : ‖(S.submatrix e id).det‖=1)
    (hFine : S.submatrix Sum.inl id=join E G) (hSource : join Q R*S=join B 0)
    (hW : IsUnit W) (hH : IsUnit (conditional W Q a))
    (hG : IsUnit (G.conjTranspose*W*G))
    (hF : IsUnit (R.conjTranspose*(covariance W Q a)⁻¹*R))
    (hRoot : IsUnit (conditional (E.conjTranspose*gaugePrecision W G*E) B a)) :
    precision (E.conjTranspose*gaugePrecision W G*E) B a=
      gaugePrecision (covariance W Q a)⁻¹ R := by
  have hc:=augmented_congruence W Q R a S E G B hFine hSource
  have he : E.conjTranspose*W*E+a • (B.conjTranspose*B)-
      E.conjTranspose*W*G*(G.conjTranspose*W*G)⁻¹*(G.conjTranspose*W*E)=
      conditional (E.conjTranspose*gaugePrecision W G*E) B a := by
    simp only [conditional,gaugePrecision,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
    abel
  have hSchur : IsUnit (E.conjTranspose*W*E+a • (B.conjTranspose*B)-
      E.conjTranspose*W*G*(G.conjTranspose*W*G)⁻¹*(G.conjTranspose*W*E)) := by
    rw [he]
    exact hRoot
  have hs : join Q R*(augmented W Q R a)⁻¹*(join Q R).conjTranspose=
      B*(conditional (E.conjTranspose*gaugePrecision W G*E) B a)⁻¹*B.conjTranspose := by
    calc
      _=join Q R*(S*(S.conjTranspose*augmented W Q R a*S)⁻¹*S.conjTranspose)*
          (join Q R).conjTranspose:=by rw [rectangular_inverse_congruence _ S e hS]
      _=(join Q R*S)*(S.conjTranspose*augmented W Q R a*S)⁻¹*(join Q R*S).conjTranspose:=by
        rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      _=B*(conditional (E.conjTranspose*gaugePrecision W G*E) B a)⁻¹*B.conjTranspose:=by
        rw [hSource,hc,inverse_block22_source _ _ _ _ B hG hSchur,he]
  have h:=augmented_source_precision W Q R ha hW hH hF
  rw [hs] at h
  exact h


/-- Positive diagonal weights give a strictly positive gauge Gram in every nonzero direction. -/
lemma weightedGradient_pos {ι : Type*} [Fintype ι] (d w : ι → ℂ)
    (hw : ∀i,0<w i) (hd : d≠0) : 0<∑i,star (d i)*w i*d i := by
  obtain ⟨i,hi⟩ : ∃i,d i≠0 := by
    by_contra hn
    apply hd
    funext i
    have h : ∀i,d i=0:=by simpa only [not_exists,not_not] using hn
    exact h i
  apply sum_pos'
  · intro j _
    exact star_left_conjugate_nonneg (hw j).le _
  · exact ⟨i,mem_univ _,star_left_conjugate_pos (hw i) (IsRegular.of_ne_zero hi)⟩


lemma diagonal_gauge_correction_entry {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (w : ι → ℂ) (G : Matrix ι κ ℂ) (r : κ → ℂ) (e f : ι) :
    (Matrix.diagonal w*G*Matrix.diagonal r*G.conjTranspose*Matrix.diagonal w) e f=
      ∑γ : κ,w e*G e γ*r γ*star (G f γ)*w f := by
  rw [Matrix.mul_diagonal,Matrix.mul_apply]
  simp_rw [Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.conjTranspose_apply]
  rw [sum_mul]


end Mettapedia.ProbabilityTheory.GaussianGaugeElimination
