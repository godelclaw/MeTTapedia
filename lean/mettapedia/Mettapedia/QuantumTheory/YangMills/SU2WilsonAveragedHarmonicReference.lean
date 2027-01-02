import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedGaugePropagator
/-!
# Exact harmonic reference cell for the averaged Wilson kernel

At trivial momentum, the full raw average supports four harmonic fine-link
modes with coefficient one half. Its soft penalty is packed exactly into a
positive Feynman precision. The fifteen actual tree gauge directions have
Fourier-minor Gram determinant one sixteenth. Their square coordinate map
has unit Jacobian and gives the actual forty-nine-dimensional conditional
determinant and source covariance. The generated harmonic precision is zero.

All four harmonic directions remain present. No massless Maxwell mode is
inverted, and no determinant sign or nonlinear finite-temperature estimate
is asserted.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
noncomputable section
open Finset
open scoped Classical Matrix ComplexOrder
namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedHarmonicReference
open StrongCouplingCrossing WilsonDyadicGeometry WilsonMaxwellBlock
open SU2WilsonAveragedFourier SU2WilsonAveragedAlias
open SU2WilsonAveragedGaugeCoordinates SU2WilsonAveragedGaugePropagator
open Mettapedia.ProbabilityTheory.GaussianGaugeElimination

lemma card_nonzeroCorner : Fintype.card NonzeroCorner=15 := by decide

lemma sum_nonzero_corner (f : Corner → ℂ) :
    (∑ε : NonzeroCorner,f ε.val)=(∑ε : Corner,f ε)-f 0 := by
  letI : Fintype {ε : Corner // ε=0}:=Subtype.fintype (fun ε : Corner=>ε=0)
  have he : (∑ε : {ε : Corner // ε=0},f ε.val)=f 0 := by
    apply Finset.sum_eq_single (s:=univ) (f:=fun ε : {ε : Corner // ε=0}=>f ε.val) ⟨0,rfl⟩
    · intro ε _ hε
      exact False.elim (hε (Subtype.ext ε.property))
    · intro hn
      exact False.elim (hn (mem_univ _))
  have h:=Fintype.sum_subtype_add_sum_subtype (fun ε : Corner=>ε=0) f
  change (∑ε : {ε : Corner // ε=0},f ε.val)+(∑ε : NonzeroCorner,f ε.val)=(∑ε : Corner,f ε) at h
  rw [he] at h
  change f 0+(∑ε : NonzeroCorner,f ε.val)=(∑ε : Corner,f ε) at h
  rw [←h]
  abel

def scalarFrame : Matrix Corner Corner ℂ:=normalizedWalshMatrix.conjTranspose

def reducedScalarFrame : Matrix NonzeroCorner NonzeroCorner ℂ:=scalarFrame.submatrix Subtype.val Subtype.val

lemma scalarFrame_gram : scalarFrame.conjTranspose*scalarFrame=1 := by
  dsimp only [scalarFrame]
  rw [Matrix.conjTranspose_conjTranspose]
  exact _root_.mul_eq_one_comm.mp normalizedWalshMatrix_gram

lemma normalizedWalshMatrix_zero_column (ε : Corner) : normalizedWalshMatrix ε 0=(1/4:ℂ) := by
  simp [normalizedWalshMatrix,complexWalshMatrix,walshMatrix]

lemma scalarFrame_zero_row (ε : Corner) : scalarFrame 0 ε=(1/4:ℂ) := by
  rw [scalarFrame,Matrix.conjTranspose_apply,normalizedWalshMatrix_zero_column]
  norm_num

def cornerOnes : Matrix NonzeroCorner NonzeroCorner ℂ:=Matrix.of (fun _ _=>1)

lemma reducedScalarFrame_gram : reducedScalarFrame.conjTranspose*reducedScalarFrame=
    1-(1/16:ℂ) • cornerOnes := by
  ext i j
  change (∑ε : NonzeroCorner,star (scalarFrame ε.val i.val)*scalarFrame ε.val j.val)=_
  rw [sum_nonzero_corner (fun ε=>star (scalarFrame ε i.val)*scalarFrame ε j.val)]
  have h:=congrFun (congrFun scalarFrame_gram i.val) j.val
  change (∑ε : Corner,star (scalarFrame ε i.val)*scalarFrame ε j.val)=_ at h
  rw [h,scalarFrame_zero_row,scalarFrame_zero_row]
  simp only [Matrix.sub_apply,Matrix.smul_apply,cornerOnes,Matrix.of_apply,smul_eq_mul,mul_one]
  have he : (1 : Matrix Corner Corner ℂ) i.val j.val=(1 : Matrix NonzeroCorner NonzeroCorner ℂ) i j := by
    simp only [Matrix.one_apply,Subtype.val_inj]
  rw [he]
  norm_num

def scalarOnes : Matrix Unit NonzeroCorner ℂ:=Matrix.of (fun _ _=>1)

lemma scalarOnes_gram : scalarOnes.conjTranspose*scalarOnes=cornerOnes := by
  ext i j
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,scalarOnes,cornerOnes,Matrix.of_apply,
    star_one,mul_one,univ_unique,sum_singleton]

lemma reducedScalarFrame_gram_det : (reducedScalarFrame.conjTranspose*reducedScalarFrame).det=(1/16:ℂ) := by
  have he : conditional (1 : Matrix NonzeroCorner NonzeroCorner ℂ) scalarOnes (-1/16)=
      1-(1/16:ℂ) • cornerOnes := by
    rw [conditional,scalarOnes_gram]
    simp only [neg_div,neg_smul,sub_eq_add_neg]
  have hc : (covariance (1 : Matrix NonzeroCorner NonzeroCorner ℂ) scalarOnes (-1/16)).det=(-1:ℂ) := by
    rw [covariance,inv_one,Matrix.mul_one,Matrix.det_unique]
    simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,
      Matrix.mul_apply,Matrix.conjTranspose_apply,
      scalarOnes,Matrix.of_apply,star_one,sum_const,card_univ,card_nonzeroCorner,
      nsmul_eq_mul,mul_one]
    norm_num
  have h:=conditional_det (1 : Matrix NonzeroCorner NonzeroCorner ℂ) scalarOnes
    (a:=(-1/16:ℂ)) (by norm_num) isUnit_one
  rw [he,Matrix.det_one,hc] at h
  norm_num at h
  rw [reducedScalarFrame_gram]
  exact h

lemma norm_det_reducedScalarFrame : ‖reducedScalarFrame.det‖=(1/4:ℝ) := by
  have h : ‖reducedScalarFrame.det‖^2=(1/16:ℝ) := by
    rw [←Complex.normSq_eq_norm_sq,
      ←Mettapedia.ProbabilityTheory.GaussianMatrixIntegral.gram_det_re,reducedScalarFrame_gram_det]
    norm_num [Complex.div_re,Complex.normSq]
  nlinarith [norm_nonneg reducedScalarFrame.det]

lemma reducedScalarFrame_unit : IsUnit reducedScalarFrame := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply isUnit_iff_ne_zero.mpr
  intro h
  have hn:=norm_det_reducedScalarFrame
  rw [h,norm_zero] at hn
  norm_num at hn

open Mettapedia.ProbabilityTheory.GaussianSchurComplement

def gaugeEmbedding : Matrix Corner NonzeroCorner ℂ:=
  fun ε i=>extendGauge (Pi.single i (1:ℂ)) ε

lemma gaugeEmbedding_mulVec (v : NonzeroCorner → ℂ) : gaugeEmbedding *ᵥ v=extendGauge v := by
  funext ε
  exact extendGauge_basis_sum v ε

lemma gaugeEmbedding_entry (ε : Corner) (i : NonzeroCorner) :
    gaugeEmbedding ε i=if ε=i.val then 1 else 0 := by
  by_cases he : ε=0
  · subst ε
    rw [gaugeEmbedding,extendGauge_zero]
    simp only [Ne.symm i.property,ite_false]
  · simp [gaugeEmbedding,extendGauge,he,Pi.single_apply,Subtype.ext_iff,eq_comm]

def rootCoordinateMatrix {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ) :
    Matrix (Corner × Fin 4) (FreeCell ⊕ NonzeroCorner) ℂ:=
  (coordinateMatrix ψ ζ).submatrix cellEdgeEquiv.symm id

lemma rootCoordinateMatrix_mulVec {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ)
    (w : FreeCell ⊕ NonzeroCorner → ℂ) (e : Corner × Fin 4) :
    (rootCoordinateMatrix ψ ζ *ᵥ w) e=
      (freeProfile (w ∘ Sum.inl)+cellGradient ψ ζ (extendGauge (w ∘ Sum.inr))) e.1 e.2 := by
  have hw : Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr)=w := by
    funext i;cases i <;> rfl
  have h:=coordinateMatrix_mulVec_actual ψ ζ (w ∘ Sum.inl) (w ∘ Sum.inr) (cellEdgeEquiv.symm e)
  rw [hw,Equiv.apply_symm_apply] at h
  exact h

lemma rootCoordinateMatrix_eq {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ) :
    rootCoordinateMatrix ψ ζ=join rootEmbedding (fullGradientMatrix ψ ζ*gaugeEmbedding) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro w
  rw [join_mulVec,←Matrix.mulVec_mulVec,gaugeEmbedding_mulVec,rootEmbedding_mulVec]
  funext e
  rw [rootCoordinateMatrix_mulVec]
  simp only [Pi.add_apply]
  rw [fullGradientMatrix_mulVec]

lemma norm_det_rootCoordinateMatrix {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ)
    (hζ : ∀μ,‖ζ μ‖=1) :
    ‖((rootCoordinateMatrix ψ ζ).submatrix cellEdgeEquiv id).det‖=1 := by
  simpa only [rootCoordinateMatrix,Matrix.submatrix_submatrix,Equiv.symm_comp_self,
    Function.id_comp,Matrix.submatrix_id_id] using norm_det_coordinateMatrix ψ ζ hζ

lemma rootCoordinateMatrix_source {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ)
    (hd : coarseGradient ψ ζ=0) :
    rawAverageMatrix ψ ζ*rootCoordinateMatrix ψ ζ=
      join (cellBlockMatrix ψ ζ) (0 : Matrix (Fin 4) NonzeroCorner ℂ) := by
  rw [rootCoordinateMatrix_eq]
  have he : rawAverageMatrix ψ ζ*(fullGradientMatrix ψ ζ*gaugeEmbedding)=0 := by
    rw [←Matrix.mul_assoc,rawAverage_gradient n ψ ζ]
    have hz : coarseGaugeMatrix ψ ζ=0 := by ext μ u;exact congrFun hd μ
    rw [hz,Matrix.zero_mul,Matrix.zero_mul]
  ext μ i
  cases i with
  | inl i=>
    change (rawAverageMatrix ψ ζ*rootEmbedding) μ i=(cellBlockMatrix ψ ζ) μ i
    rw [rawAverage_root]
  | inr i=>
    change (rawAverageMatrix ψ ζ*(fullGradientMatrix ψ ζ*gaugeEmbedding)) μ i=0
    rw [he]
    rfl

lemma aliasBasePhase_zero (n : ℕ) : aliasBasePhase n (0 : Site 4 n)=fun _=>1 := by
  funext μ
  simp only [aliasBasePhase,Pi.zero_apply,ZMod.val_zero,Nat.cast_zero,zero_div,mul_zero,
    Circle.exp_zero,Circle.coe_one]

lemma aliasCellFrame_zero (n : ℕ) : aliasCellFrame n (0 : Site 4 n)=normalizedWalshMatrix := by
  rw [aliasCellFrame_eq,aliasBasePhase_zero]
  have he : MaxwellAveragedBackground.cellPhase (fun _ : Fin 4=>(1:ℂ))=fun _=>1 := by
    funext ε
    simp only [MaxwellAveragedBackground.cellPhase,one_pow,prod_const_one]
  rw [he,Matrix.diagonal_one,Matrix.one_mul]

lemma momentumChar_zero (n : ℕ) (x : Site 4 n) : momentumChar n 0 x=1 := by
  simp [momentumChar]

lemma coarseGradient_zero (n : ℕ) : coarseGradient (momentumChar n 0) (fun _=>1)=0 := by
  funext μ
  simp only [coarseGradient,momentumChar_zero,one_pow,mul_one,sub_self,Pi.zero_apply]

lemma modeGradient_alias_zero (n : ℕ) (ε : Corner) (μ : Fin 4) :
    modeGradient (fun _=>1) (momentumChar (doubleIndex n) (aliasMomentum n 0 ε)) μ=
      (-1:ℂ)^((ε μ).val)-1 := by
  rw [modeGradient,aliasMomentum_step]
  simp only [Pi.zero_apply,ZMod.val_zero,Nat.cast_zero,zero_div,mul_zero,Circle.exp_zero,
    Circle.coe_one,one_mul]

lemma aliasGradient_zero_column (n : ℕ) (e : Corner × Fin 4) : aliasGradientMatrix n 0 (fun _=>1) e 0=0 := by
  unfold aliasGradientMatrix
  by_cases he : e.1=0
  · rw [he,ite_eq_left rfl,modeGradient_alias_zero]
    simp only [Pi.zero_apply,Fin.val_zero,pow_zero,sub_self]
  · rw [ite_eq_right he]

lemma scalar_alias_gaugeEmbedding (n : ℕ) (ε : Corner) (i : NonzeroCorner) :
    ((aliasCellFrame n 0).conjTranspose*gaugeEmbedding) ε i=scalarFrame ε i.val := by
  rw [aliasCellFrame_zero]
  simp only [Matrix.mul_apply,gaugeEmbedding_entry,mul_ite,mul_one,mul_zero,
    sum_ite_eq',mem_univ,ite_true]
  rfl

def nonzeroAliasGradient (n : ℕ) : Matrix (Corner × Fin 4) NonzeroCorner ℂ:=
  (aliasGradientMatrix n 0 (fun _=>1)).submatrix id Subtype.val

lemma full_treeGradient_factor (n : ℕ) :
    fullGradientMatrix (momentumChar n 0) (fun _=>1)*gaugeEmbedding=
      linkCellFrame n 0*nonzeroAliasGradient n*reducedScalarFrame := by
  rw [fullGradientMatrix_recover]
  have he : aliasGradientMatrix n 0 (fun _=>1)*((aliasCellFrame n 0).conjTranspose*gaugeEmbedding)=
      nonzeroAliasGradient n*reducedScalarFrame := by
    ext e i
    simp only [Matrix.mul_apply]
    change (∑ε : Corner,aliasGradientMatrix n 0 (fun _=>1) e ε*
      ((aliasCellFrame n 0).conjTranspose*gaugeEmbedding) ε i)=_
    simp_rw [scalar_alias_gaugeEmbedding]
    have hs:=sum_nonzero_corner (fun ε=>aliasGradientMatrix n 0 (fun _=>1) e ε*scalarFrame ε i.val)
    rw [aliasGradient_zero_column,zero_mul,sub_zero] at hs
    exact hs.symm
  calc
    _=linkCellFrame n 0*(aliasGradientMatrix n 0 (fun _=>1)*
        ((aliasCellFrame n 0).conjTranspose*gaugeEmbedding)):=by simp only [Matrix.mul_assoc]
    _=_:=by rw [he,Matrix.mul_assoc]

lemma nonzeroAliasGradient_gram (n : ℕ) (w : Corner × Fin 4 → ℂ) :
    (nonzeroAliasGradient n).conjTranspose*Matrix.diagonal w*nonzeroAliasGradient n=
      Matrix.diagonal (fun ε : NonzeroCorner=>aliasGaugeWeight n 0 (fun _=>1) w ε.val) := by
  have he : ((aliasGradientMatrix n 0 (fun _=>1)).conjTranspose*Matrix.diagonal w*
      aliasGradientMatrix n 0 (fun _=>1)).submatrix Subtype.val Subtype.val=
      (nonzeroAliasGradient n).conjTranspose*Matrix.diagonal w*nonzeroAliasGradient n := by
    rw [Matrix.submatrix_mul _ _ Subtype.val (Equiv.refl (Corner × Fin 4)) Subtype.val
      (Equiv.refl (Corner × Fin 4)).bijective]
    simp only [Equiv.coe_refl]
    rw [Matrix.submatrix_mul _ _ Subtype.val (Equiv.refl (Corner × Fin 4)) id
      (Equiv.refl (Corner × Fin 4)).bijective]
    simp only [Equiv.coe_refl,Matrix.submatrix_id_id]
    rw [←Matrix.conjTranspose_submatrix]
    rfl
  rw [←he,aliasGradientMatrix_gram]
  ext i j
  simp only [Matrix.submatrix_apply,Matrix.diagonal_apply,Subtype.val_inj]

lemma full_treeGradient_gram (n : ℕ) (w : Corner × Fin 4 → ℂ) :
    (fullGradientMatrix (momentumChar n 0) (fun _=>1)*gaugeEmbedding).conjTranspose*
      feynmanMatrix n 0 w*(fullGradientMatrix (momentumChar n 0) (fun _=>1)*gaugeEmbedding)=
      reducedScalarFrame.conjTranspose*
        Matrix.diagonal (fun ε : NonzeroCorner=>aliasGaugeWeight n 0 (fun _=>1) w ε.val)*reducedScalarFrame := by
  rw [full_treeGradient_factor,feynmanMatrix]
  calc
    _=reducedScalarFrame.conjTranspose*(nonzeroAliasGradient n).conjTranspose*
        ((linkCellFrame n 0).conjTranspose*linkCellFrame n 0)*Matrix.diagonal w*
        ((linkCellFrame n 0).conjTranspose*linkCellFrame n 0)*nonzeroAliasGradient n*reducedScalarFrame:=by
      simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
    _=_:=by
      simp only [linkCellFrame_gram,Matrix.mul_one]
      rw [Matrix.mul_assoc reducedScalarFrame.conjTranspose (nonzeroAliasGradient n).conjTranspose,
        Matrix.mul_assoc reducedScalarFrame.conjTranspose,
        nonzeroAliasGradient_gram]

lemma full_treeGradient_gram_det (n : ℕ) (w : Corner × Fin 4 → ℂ) :
    ((fullGradientMatrix (momentumChar n 0) (fun _=>1)*gaugeEmbedding).conjTranspose*
      feynmanMatrix n 0 w*(fullGradientMatrix (momentumChar n 0) (fun _=>1)*gaugeEmbedding)).det=
      (1/16:ℂ)*∏ε : NonzeroCorner,aliasGaugeWeight n 0 (fun _=>1) w ε.val := by
  rw [full_treeGradient_gram,Matrix.det_mul,Matrix.det_mul,Matrix.det_conjTranspose,Matrix.det_diagonal]
  have hu : star reducedScalarFrame.det*reducedScalarFrame.det=(1/16:ℂ) := by
    rw [Complex.star_def,Complex.conj_mul',norm_det_reducedScalarFrame]
    norm_num
  calc
    _=(star reducedScalarFrame.det*reducedScalarFrame.det)*
        (∏ε : NonzeroCorner,aliasGaugeWeight n 0 (fun _=>1) w ε.val):=by
      rw [Complex.star_def]
      ring
    _=_:=by rw [hu]

lemma fineGradient_nonzero (n : ℕ) (ε : NonzeroCorner) :
    modeGradient (fun _=>1) (momentumChar (doubleIndex n) (aliasMomentum n 0 ε.val))≠0 := by
  intro hz
  apply ε.property
  funext μ
  by_cases h0 : ε.val μ=0
  · exact h0
  · have hv : (ε.val μ).val=1 := by
      have hb : (ε.val μ).val<2:=(ε.val μ).isLt
      have hn : (ε.val μ).val≠0:=fun h=>h0 (Fin.ext h)
      omega
    have h1 : ε.val μ=1:=Fin.ext hv
    have h:=congrFun hz μ
    rw [modeGradient_alias_zero,h1] at h
    norm_num at h

lemma full_treeGradient_gram_posDef (n : ℕ) (w : Corner × Fin 4 → ℂ) (hw : ∀e,0<w e) :
    ((fullGradientMatrix (momentumChar n 0) (fun _=>1)*gaugeEmbedding).conjTranspose*
      feynmanMatrix n 0 w*(fullGradientMatrix (momentumChar n 0) (fun _=>1)*gaugeEmbedding)).PosDef := by
  rw [full_treeGradient_gram]
  apply Matrix.PosDef.conjTranspose_mul_mul_same _ (Matrix.mulVec_injective_iff_isUnit.mpr reducedScalarFrame_unit)
  apply Matrix.PosDef.diagonal
  intro ε
  exact weightedGradient_pos _ _ (fun μ=>hw (ε.val,μ)) (fineGradient_nonzero n ε)

lemma nonzero_gaugePrecision (n : ℕ) (w : Corner × Fin 4 → ℂ)
    (hℓ : ∀ε : NonzeroCorner,aliasGaugeWeight n 0 (fun _=>1) w ε.val≠0) :
    gaugePrecision (Matrix.diagonal w) (nonzeroAliasGradient n)=aliasProjectedMatrix n 0 (fun _=>1) w := by
  unfold gaugePrecision
  rw [nonzeroAliasGradient_gram,diagonal_inverse _ hℓ]
  unfold aliasProjectedMatrix
  apply congrArg (fun X : Matrix (Corner × Fin 4) (Corner × Fin 4) ℂ=>Matrix.diagonal w-X)
  ext e f
  rw [diagonal_gauge_correction_entry,diagonal_gauge_correction_entry]
  have hs:=sum_nonzero_corner (fun ε=>w e*aliasGradientMatrix n 0 (fun _=>1) e ε*
    (aliasGaugeWeight n 0 (fun _=>1) w ε)⁻¹*star (aliasGradientMatrix n 0 (fun _=>1) f ε)*w f)
  rw [aliasGradient_zero_column,mul_zero,zero_mul,zero_mul,zero_mul,sub_zero] at hs
  exact hs

lemma full_tree_gaugePrecision (n : ℕ) (w : Corner × Fin 4 → ℂ)
    (hℓ : ∀ε : NonzeroCorner,aliasGaugeWeight n 0 (fun _=>1) w ε.val≠0) :
    gaugePrecision (feynmanMatrix n 0 w) (fullGradientMatrix (momentumChar n 0) (fun _=>1)*gaugeEmbedding)=
      linkCellFrame n 0*aliasPhysicalMatrix n 0 (fun _=>1) w*(linkCellFrame n 0).conjTranspose := by
  rw [full_treeGradient_factor,gaugePrecision_basis _ _ _ reducedScalarFrame_unit]
  unfold feynmanMatrix
  rw [gaugePrecision_unitary_left _ _ _ (linkCellFrame_gram n 0),
    nonzero_gaugePrecision n w hℓ,aliasProjectedMatrix_eq]

lemma cellMean_alias_zero (n : ℕ) (ε : Corner) :
    cellMean (fun _=>1) (fun δ=>momentumChar (doubleIndex n) (aliasMomentum n 0 ε) (offset n δ))=
      if ε=0 then 1 else 0 := by
  have hcol (δ : Corner) : aliasCellFrame n 0 δ 0=(1/4:ℂ) := by
    rw [aliasCellFrame_zero,normalizedWalshMatrix_zero_column]
  have hmean : cellMean (fun _=>1)
      (fun δ=>momentumChar (doubleIndex n) (aliasMomentum n 0 ε) (offset n δ))=
      (1/4:ℂ)*∑δ : Corner,aliasCellFrame n 0 δ ε := by
    simp only [cellMean,MaxwellAveragedBackground.cellPhase,one_pow,prod_const_one,
      one_mul,aliasCellFrame,←mul_sum]
    ring
  have h:=congrFun (congrFun (aliasCellFrame_gram n 0) (0 : Corner)) ε
  change (∑δ : Corner,star (aliasCellFrame n 0 δ 0)*aliasCellFrame n 0 δ ε)=_ at h
  simp_rw [hcol,show star (1/4:ℂ)=(1/4:ℂ) by norm_num] at h
  rw [←mul_sum,←hmean] at h
  simpa only [Matrix.one_apply,eq_comm] using h

lemma rawSymbol_alias_zero (n : ℕ) (ε : Corner) (μ : Fin 4) :
    rawSymbol (fun _=>1) (momentumChar (doubleIndex n) (aliasMomentum n 0 ε)) μ=
      if ε=0 then 2 else 0 := by
  rw [rawSymbol,cellMean_alias_zero]
  by_cases he : ε=0
  · subst ε
    rw [ite_eq_left rfl,one_mul]
    rw [aliasMomentum_step]
    simp only [Pi.zero_apply,ZMod.val_zero,Nat.cast_zero,zero_div,mul_zero,Circle.exp_zero,
      Circle.coe_one,Fin.val_zero,pow_zero,mul_one,ite_true]
    norm_num
  · simp only [he,ite_false,zero_mul]

/-- No coarse gauge scalar is removed at zero covariant momentum. The
fifteen actual tree directions alone give this exact square quotient. -/
lemma rooted_gauge_det {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ)
    (hζ : ∀μ,‖ζ μ‖=1) (W : Matrix (Corner × Fin 4) (Corner × Fin 4) ℂ)
    (hG : IsUnit ((fullGradientMatrix ψ ζ*gaugeEmbedding).conjTranspose*W*
      (fullGradientMatrix ψ ζ*gaugeEmbedding))) :
    ((fullGradientMatrix ψ ζ*gaugeEmbedding).conjTranspose*W*(fullGradientMatrix ψ ζ*gaugeEmbedding)).det*
      (rootEmbedding.conjTranspose*gaugePrecision W (fullGradientMatrix ψ ζ*gaugeEmbedding)*rootEmbedding).det=W.det := by
  let G:=fullGradientMatrix ψ ζ*gaugeEmbedding
  have h:=rectangular_congruence_det W (rootCoordinateMatrix ψ ζ) cellEdgeEquiv
    (norm_det_rootCoordinateMatrix ψ ζ hζ)
  rw [rootCoordinateMatrix_eq,join_conjTranspose,stack_mul,stack_mul_join] at h
  let _:=hG.invertible
  rw [Matrix.det_fromBlocks₂₂] at h
  simp only [Matrix.invOf_eq_nonsing_inv] at h
  have he : rootEmbedding.conjTranspose*W*rootEmbedding-
      rootEmbedding.conjTranspose*W*G*(G.conjTranspose*W*G)⁻¹*(G.conjTranspose*W*rootEmbedding)=
      rootEmbedding.conjTranspose*gaugePrecision W G*rootEmbedding := by
    simp only [gaugePrecision,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
  rw [he] at h
  exact h

lemma rooted_gauge_source {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ)
    (hζ : ∀μ,‖ζ μ‖=1) (W : Matrix (Corner × Fin 4) (Corner × Fin 4) ℂ)
    (hd : coarseGradient ψ ζ=0)
    (hG : IsUnit ((fullGradientMatrix ψ ζ*gaugeEmbedding).conjTranspose*W*
      (fullGradientMatrix ψ ζ*gaugeEmbedding)))
    (hRoot : IsUnit (rootEmbedding.conjTranspose*
      gaugePrecision W (fullGradientMatrix ψ ζ*gaugeEmbedding)*rootEmbedding)) :
    rawAverageMatrix ψ ζ*W⁻¹*(rawAverageMatrix ψ ζ).conjTranspose=
      cellBlockMatrix ψ ζ*(rootEmbedding.conjTranspose*
        gaugePrecision W (fullGradientMatrix ψ ζ*gaugeEmbedding)*rootEmbedding)⁻¹*
          (cellBlockMatrix ψ ζ).conjTranspose := by
  let G:=fullGradientMatrix ψ ζ*gaugeEmbedding
  let S:=rootCoordinateMatrix ψ ζ
  have hS:=norm_det_rootCoordinateMatrix ψ ζ hζ
  have hSsrc:=rootCoordinateMatrix_source ψ ζ hd
  have hc : S.conjTranspose*W*S=
      Matrix.fromBlocks (rootEmbedding.conjTranspose*W*rootEmbedding) (rootEmbedding.conjTranspose*W*G)
        (G.conjTranspose*W*rootEmbedding) (G.conjTranspose*W*G) := by
    dsimp only [S]
    rw [rootCoordinateMatrix_eq,join_conjTranspose,stack_mul,stack_mul_join]
  have he : rootEmbedding.conjTranspose*W*rootEmbedding-
      rootEmbedding.conjTranspose*W*G*(G.conjTranspose*W*G)⁻¹*(G.conjTranspose*W*rootEmbedding)=
      rootEmbedding.conjTranspose*gaugePrecision W G*rootEmbedding := by
    simp only [gaugePrecision,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
  have hSchur : IsUnit (rootEmbedding.conjTranspose*W*rootEmbedding-
      rootEmbedding.conjTranspose*W*G*(G.conjTranspose*W*G)⁻¹*(G.conjTranspose*W*rootEmbedding)) := by
    rw [he]
    exact hRoot
  calc
    _=rawAverageMatrix ψ ζ*(S*(S.conjTranspose*W*S)⁻¹*S.conjTranspose)*(rawAverageMatrix ψ ζ).conjTranspose:=by
      rw [rectangular_inverse_congruence _ S cellEdgeEquiv hS]
    _=(rawAverageMatrix ψ ζ*S)*(S.conjTranspose*W*S)⁻¹*(rawAverageMatrix ψ ζ*S).conjTranspose:=by
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    _=_:=by rw [hSsrc,hc,inverse_block22_source _ _ _ _ (cellBlockMatrix ψ ζ) hG hSchur,he]

lemma rawAliasMatrix_zero_entry (n : ℕ) (μ : Fin 4) (e : Corner × Fin 4) :
    rawAliasMatrix n 0 (fun _=>1) μ e=if e.1=0 ∧ e.2=μ then (1/2:ℂ) else 0 := by
  rw [rawAliasMatrix,rawSymbol_alias_zero]
  by_cases h0 : e.1=0 <;> by_cases hμ : e.2=μ <;> norm_num [h0,hμ]

def harmonicProjection : Matrix (Corner × Fin 4) (Corner × Fin 4) ℂ:=
  Matrix.diagonal (fun e=>if e.1=0 then 1 else 0)

lemma rawAliasMatrix_zero_gram (n : ℕ) :
    (rawAliasMatrix n 0 (fun _=>1)).conjTranspose*rawAliasMatrix n 0 (fun _=>1)=
      (1/4:ℂ) • harmonicProjection := by
  ext e f
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,rawAliasMatrix_zero_entry]
  by_cases he : e.1=0 <;> by_cases hf : f.1=0
  · simp only [he,hf,true_and,apply_ite star,star_zero,ite_mul,mul_ite,mul_zero,zero_mul,
      sum_ite_eq,mem_univ,ite_true,Matrix.smul_apply,smul_eq_mul,harmonicProjection,
      Matrix.diagonal_apply]
    by_cases hef : e=f
    · subst f
      simp only [ite_true,star_div₀,star_one,star_ofNat]
      norm_num
    · have hμ : e.2≠f.2:=by intro h;apply hef;exact Prod.ext (he.trans hf.symm) h
      simp only [hμ,hef,ite_false]
  · simp [he,hf,harmonicProjection,show e≠f by intro h;exact hf (h ▸ he)]
  · simp [he,hf,harmonicProjection,show e≠f by intro h;exact he (h.symm ▸ hf)]
  · simp [he,hf,harmonicProjection,Matrix.diagonal_apply]

lemma rawAliasMatrix_recover (n : ℕ) (p : Site 4 n) (ζ : Fin 4 → ℂ) :
    rawAverageMatrix (momentumChar n p) ζ=rawAliasMatrix n p ζ*(linkCellFrame n p).conjTranspose := by
  rw [←rawAverage_alias,Matrix.mul_assoc]
  have hu : linkCellFrame n p*(linkCellFrame n p).conjTranspose=1:=
    _root_.mul_eq_one_comm.mp (linkCellFrame_gram n p)
  rw [hu,Matrix.mul_one]

lemma rawAverage_zero_gram (n : ℕ) :
    (rawAverageMatrix (momentumChar n 0) (fun _=>1)).conjTranspose*
      rawAverageMatrix (momentumChar n 0) (fun _=>1)=
      linkCellFrame n 0*((1/4:ℂ) • harmonicProjection)*(linkCellFrame n 0).conjTranspose := by
  rw [rawAliasMatrix_recover,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  calc
    _=linkCellFrame n 0*((rawAliasMatrix n 0 (fun _=>1)).conjTranspose*
      rawAliasMatrix n 0 (fun _=>1))*(linkCellFrame n 0).conjTranspose:=by simp only [Matrix.mul_assoc]
    _=_:=by rw [rawAliasMatrix_zero_gram]

def packedWeights (a : ℂ) (w : Corner × Fin 4 → ℂ) (e : Corner × Fin 4) : ℂ:=
  if e.1=0 then a/4 else w e

lemma packedWeights_pos {a : ℂ} (ha : 0<a) (w : Corner × Fin 4 → ℂ)
    (hw : ∀e,0<w e) (e : Corner × Fin 4) : 0<packedWeights a w e := by
  unfold packedWeights
  split_ifs
  · exact div_pos ha (by norm_num [Complex.lt_def])
  · exact hw e

lemma aliasGaugeWeight_packed (n : ℕ) (a : ℂ) (w : Corner × Fin 4 → ℂ) (ε : NonzeroCorner) :
    aliasGaugeWeight n 0 (fun _=>1) (packedWeights a w) ε.val=
      aliasGaugeWeight n 0 (fun _=>1) w ε.val := by
  simp only [aliasGaugeWeight,packedWeights,ε.property,ite_false]

def zeroAliasPhysicalMatrix (n : ℕ) (w : Corner × Fin 4 → ℂ) :
    Matrix (Corner × Fin 4) (Corner × Fin 4) ℂ:=fun e f=>
  if e.1=0 then 0 else aliasPhysicalMatrix n 0 (fun _=>1) w e f

lemma aliasPhysicalMatrix_packed (n : ℕ) (a : ℂ) (w : Corner × Fin 4 → ℂ) :
    aliasPhysicalMatrix n 0 (fun _=>1) (packedWeights a w)=
      zeroAliasPhysicalMatrix n w+(a/4) • harmonicProjection := by
  ext e f
  rcases e with ⟨ε,μ⟩
  rcases f with ⟨δ,ν⟩
  by_cases hε : ε=0
  · subst ε
    by_cases hδ : δ=0
    · subst δ
      simp only [aliasPhysicalMatrix,ite_true,modePrecision,modeGradient_alias_zero,
        Pi.zero_apply,Fin.val_zero,pow_zero,sub_self,mul_zero,zero_mul,sum_const_zero,
        inv_zero,Matrix.of_apply,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,
        zeroAliasPhysicalMatrix,harmonicProjection,Matrix.diagonal_apply,packedWeights]
      by_cases h : μ=ν <;> simp [h]
    · simp only [aliasPhysicalMatrix,Ne.symm hδ,ite_false,zeroAliasPhysicalMatrix,
        Matrix.add_apply,Matrix.smul_apply,harmonicProjection,Matrix.diagonal_apply]
      have he : (0,μ)≠(δ,ν):=by intro h;exact hδ (congrArg Prod.fst h).symm
      simp [he]
  · by_cases h : ε=δ
    · subst δ
      simp only [aliasPhysicalMatrix,ite_true,zeroAliasPhysicalMatrix,hε,ite_false,
        Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,harmonicProjection,Matrix.diagonal_apply,
        packedWeights,modePrecision,Matrix.sub_apply,Matrix.of_apply]
      by_cases he : (ε,μ)=(ε,ν) <;> simp [he]
    · simp [aliasPhysicalMatrix,zeroAliasPhysicalMatrix,hε,h,harmonicProjection,
        show (ε,μ)≠(δ,ν) by intro he;exact h (congrArg Prod.fst he)]

lemma rooted_gauge_root_unit {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ)
    (hζ : ∀μ,‖ζ μ‖=1) (W : Matrix (Corner × Fin 4) (Corner × Fin 4) ℂ)
    (hW : IsUnit W)
    (hG : IsUnit ((fullGradientMatrix ψ ζ*gaugeEmbedding).conjTranspose*W*
      (fullGradientMatrix ψ ζ*gaugeEmbedding))) :
    IsUnit (rootEmbedding.conjTranspose*
      gaugePrecision W (fullGradientMatrix ψ ζ*gaugeEmbedding)*rootEmbedding) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply isUnit_iff_ne_zero.mpr
  intro h0
  have h:=rooted_gauge_det ψ ζ hζ W hG
  rw [h0,mul_zero] at h
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hW).ne_zero h.symm

lemma prod_corner_split (f : Corner → ℂ) :
    (∏ε : Corner,f ε)=f 0*∏ε : NonzeroCorner,f ε.val := by
  letI : Fintype {ε : Corner // ε=0}:=Subtype.fintype (fun ε : Corner=>ε=0)
  have he : (∏ε : {ε : Corner // ε=0},f ε.val)=f 0 := by
    apply Finset.prod_eq_single (s:=univ) (f:=fun ε : {ε : Corner // ε=0}=>f ε.val) ⟨0,rfl⟩
    · intro ε _ hε
      exact False.elim (hε (Subtype.ext ε.property))
    · intro hn
      exact False.elim (hn (mem_univ _))
  have h:=Fintype.prod_subtype_mul_prod_subtype (fun ε : Corner=>ε=0) f
  change (∏ε : {ε : Corner // ε=0},f ε.val)*(∏ε : NonzeroCorner,f ε.val)=(∏ε : Corner,f ε) at h
  rw [he] at h
  exact h.symm

lemma prod_packedWeights (a : ℂ) (w : Corner × Fin 4 → ℂ) :
    (∏e : Corner × Fin 4,packedWeights a w e)=(a/4)^4*∏ε : NonzeroCorner,∏μ : Fin 4,w (ε.val,μ) := by
  rw [Fintype.prod_prod_type,prod_corner_split]
  simp only [packedWeights,ite_true,prod_const,card_univ,Fintype.card_fin]
  refine congrArg (fun z : ℂ => (a/4)^4 * z) ?_
  apply prod_congr rfl
  intro ε _
  simp only [if_neg ε.property]

lemma harmonic_soft_matrix (n : ℕ) (a : ℂ) :
    linkCellFrame n 0*((a/4) • harmonicProjection)*(linkCellFrame n 0).conjTranspose=
      a • ((rawAverageMatrix (momentumChar n 0) (fun _=>1)).conjTranspose*
        rawAverageMatrix (momentumChar n 0) (fun _=>1)) := by
  rw [rawAverage_zero_gram]
  simp only [Matrix.mul_smul,Matrix.smul_mul,smul_smul]
  congr 1
  ring

lemma zeroAliasPhysicalMatrix_of_family (n : ℕ) (w : Corner × Fin 4 → ℂ)
    (K : AddChar (Site 4 (doubleIndex n)) ℂ → Matrix (Fin 4) (Fin 4) ℂ)
    (hK : ∀ε : Corner,K (momentumChar (doubleIndex n) (aliasMomentum n 0 ε))=
      if ε=0 then 0 else modePrecision
        (modeGradient (fun _=>1) (momentumChar (doubleIndex n) (aliasMomentum n 0 ε)))
        (fun μ=>w (ε,μ))) :
    zeroAliasPhysicalMatrix n w=Matrix.of (fun e f : Corner × Fin 4=>
      if e.1=f.1 then K (momentumChar (doubleIndex n) (aliasMomentum n 0 e.1)) e.2 f.2 else 0) := by
  ext e f
  rw [Matrix.of_apply,hK]
  by_cases he : e.1=0 <;> by_cases hef : e.1=f.1 <;>
    simp only [zeroAliasPhysicalMatrix,aliasPhysicalMatrix,apply_ite,he,hef,ite_true,ite_false,Matrix.zero_apply,ite_self]
  all_goals split_ifs <;> rfl

lemma packed_root_conditional (n : ℕ) (α : ℝ) (w : Corner × Fin 4 → ℂ)
    (hℓ : ∀ε : NonzeroCorner,aliasGaugeWeight n 0 (fun _=>1) w ε.val≠0)
    (K : AddChar (Site 4 (doubleIndex n)) ℂ → Matrix (Fin 4) (Fin 4) ℂ)
    (hK : ∀ε : Corner,K (momentumChar (doubleIndex n) (aliasMomentum n 0 ε))=
      if ε=0 then 0 else modePrecision
        (modeGradient (fun _=>1) (momentumChar (doubleIndex n) (aliasMomentum n 0 ε)))
        (fun μ=>w (ε,μ))) :
    rootEmbedding.conjTranspose*gaugePrecision (feynmanMatrix n 0 (packedWeights α w))
      (fullGradientMatrix (momentumChar n 0) (fun _=>1)*gaugeEmbedding)*rootEmbedding=
      cellConditional (momentumChar n 0) α (fun _=>1) K := by
  have hp : ∀ε : NonzeroCorner,aliasGaugeWeight n 0 (fun _=>1) (packedWeights α w) ε.val≠0 := by
    intro ε
    rw [aliasGaugeWeight_packed]
    exact hℓ ε
  rw [full_tree_gaugePrecision n _ hp,aliasPhysicalMatrix_packed,
    Matrix.mul_add,Matrix.add_mul,harmonic_soft_matrix,Matrix.mul_add,Matrix.add_mul]
  rw [zeroAliasPhysicalMatrix_of_family n w K hK,spectralMatrix_root_alias]
  have hpen : rootEmbedding.conjTranspose*((α:ℂ) •
      ((rawAverageMatrix (momentumChar n 0) (fun _=>1)).conjTranspose*
        rawAverageMatrix (momentumChar n 0) (fun _=>1)))*rootEmbedding=
      (α:ℂ) • ((cellBlockMatrix (momentumChar n 0) (fun _=>1)).conjTranspose*
        cellBlockMatrix (momentumChar n 0) (fun _=>1)) := by
    rw [Matrix.mul_smul,Matrix.smul_mul]
    refine congrArg (fun M : Matrix FreeCell FreeCell ℂ => (α : ℂ) • M) ?_
    rw [←rawAverage_root,Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [hpen]
  rfl

lemma rawVariance_packed (n : ℕ) {a : ℂ} (ha : a≠0) (w : Corner × Fin 4 → ℂ) (μ : Fin 4) :
    rawAliasVariance n 0 (fun _=>1) (fun e=>(packedWeights a w e)⁻¹) μ=a⁻¹ := by
  unfold rawAliasVariance
  simp_rw [rawSymbol_alias_zero]
  have he : (∑ε : Corner,(if ε=0 then (2:ℂ) else 0)*(packedWeights a w (ε,μ))⁻¹*
      star (if ε=0 then (2:ℂ) else 0))=2*(a/4)⁻¹*2 := by
    rw [sum_eq_single (0 : Corner)]
    · simp only [ite_true,packedWeights,star_ofNat]
    · intro ε _ hε
      simp only [hε,ite_false,zero_mul]
    · intro hn
      exact False.elim (hn (mem_univ _))
  rw [he]
  field_simp
  norm_num

lemma rawAverage_packed_inverse (n : ℕ) {a : ℂ} (ha : 0<a)
    (w : Corner × Fin 4 → ℂ) (hw : ∀e,0<w e) :
    rawAverageMatrix (momentumChar n 0) (fun _=>1)*(feynmanMatrix n 0 (packedWeights a w))⁻¹*
        (rawAverageMatrix (momentumChar n 0) (fun _=>1)).conjTranspose=
      a⁻¹ • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  rw [rawAverage_feynman_inverse n 0 (fun _=>1) _
    (fun e=>ne_of_gt (packedWeights_pos ha w hw e))]
  have he : rawAliasVariance n 0 (fun _=>1) (fun e=>(packedWeights a w e)⁻¹)=fun _=>a⁻¹:=
    funext (rawVariance_packed n (ne_of_gt ha) w)
  rw [he]
  ext μ ν
  by_cases h : μ=ν <;> simp [h]

lemma aliasGaugeWeight_nonzero_pos (n : ℕ) (w : Corner × Fin 4 → ℂ)
    (hw : ∀e,0<w e) (ε : NonzeroCorner) :
    0<aliasGaugeWeight n 0 (fun _=>1) w ε.val :=
  weightedGradient_pos _ _ (fun μ=>hw (ε.val,μ)) (fineGradient_nonzero n ε)

/-- The four harmonic directions contribute the exact factor alpha^4/16;
only the fifteen nonzero alias gauge directions are divided out. -/
theorem zero_conditional_determinant (n : ℕ) {α : ℝ} (hα : 0<α)
    (w : Corner × Fin 4 → ℂ) (hw : ∀e,0<w e)
    (K : AddChar (Site 4 (doubleIndex n)) ℂ → Matrix (Fin 4) (Fin 4) ℂ)
    (hK : ∀ε : Corner,K (momentumChar (doubleIndex n) (aliasMomentum n 0 ε))=
      if ε=0 then 0 else modePrecision
        (modeGradient (fun _=>1) (momentumChar (doubleIndex n) (aliasMomentum n 0 ε)))
        (fun μ=>w (ε,μ))) :
    (∏ε : NonzeroCorner,aliasGaugeWeight n 0 (fun _=>1) w ε.val)*
      (cellConditional (momentumChar n 0) α (fun _=>1) K).det=
      (α:ℂ)^4/16*∏ε : NonzeroCorner,∏μ : Fin 4,w (ε.val,μ) := by
  have hpos : 0<(α:ℂ):=Complex.zero_lt_real.mpr hα
  have hp:=packedWeights_pos hpos w hw
  have hℓ : ∀ε : NonzeroCorner,aliasGaugeWeight n 0 (fun _=>1) w ε.val≠0:=
    fun ε=>ne_of_gt (aliasGaugeWeight_nonzero_pos n w hw ε)
  have h:=rooted_gauge_det (momentumChar n 0) (fun _=>1) (fun _=>norm_one)
    (feynmanMatrix n 0 (packedWeights α w))
    (full_treeGradient_gram_posDef n _ hp).isUnit
  rw [full_treeGradient_gram_det,packed_root_conditional n α w hℓ K hK,
    feynmanMatrix_det,prod_packedWeights] at h
  simp_rw [aliasGaugeWeight_packed] at h
  linear_combination (16:ℂ)*h

/-- Exact coarse source covariance at zero momentum, without inversion of
the massless physical symbol. The positive packed precision is inverted. -/
theorem zero_conditional_source (n : ℕ) {α : ℝ} (hα : 0<α)
    (w : Corner × Fin 4 → ℂ) (hw : ∀e,0<w e)
    (K : AddChar (Site 4 (doubleIndex n)) ℂ → Matrix (Fin 4) (Fin 4) ℂ)
    (hK : ∀ε : Corner,K (momentumChar (doubleIndex n) (aliasMomentum n 0 ε))=
      if ε=0 then 0 else modePrecision
        (modeGradient (fun _=>1) (momentumChar (doubleIndex n) (aliasMomentum n 0 ε)))
        (fun μ=>w (ε,μ))) :
    cellBlockMatrix (momentumChar n 0) (fun _=>1)*
      (cellConditional (momentumChar n 0) α (fun _=>1) K)⁻¹*
        (cellBlockMatrix (momentumChar n 0) (fun _=>1)).conjTranspose=
      (α:ℂ)⁻¹ • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have hpos : 0<(α:ℂ):=Complex.zero_lt_real.mpr hα
  have hp:=packedWeights_pos hpos w hw
  have hℓ : ∀ε : NonzeroCorner,aliasGaugeWeight n 0 (fun _=>1) w ε.val≠0:=
    fun ε=>ne_of_gt (aliasGaugeWeight_nonzero_pos n w hw ε)
  have hG:=(full_treeGradient_gram_posDef n _ hp).isUnit
  have hW:=(feynmanMatrix_posDef n 0 _ hp).isUnit
  have hRoot:=rooted_gauge_root_unit (momentumChar n 0) (fun _=>1) (fun _=>norm_one) _ hW hG
  have h:=rooted_gauge_source (momentumChar n 0) (fun _=>1) (fun _=>norm_one)
    (feynmanMatrix n 0 (packedWeights α w)) (coarseGradient_zero n) hG hRoot
  rw [packed_root_conditional n α w hℓ K hK,rawAverage_packed_inverse n hpos w hw] at h
  exact h.symm

theorem zero_generated_symbol (n : ℕ) {α : ℝ} (hα : 0<α)
    (w : Corner × Fin 4 → ℂ) (hw : ∀e,0<w e)
    (K : AddChar (Site 4 (doubleIndex n)) ℂ → Matrix (Fin 4) (Fin 4) ℂ)
    (hK : ∀ε : Corner,K (momentumChar (doubleIndex n) (aliasMomentum n 0 ε))=
      if ε=0 then 0 else modePrecision
        (modeGradient (fun _=>1) (momentumChar (doubleIndex n) (aliasMomentum n 0 ε)))
        (fun μ=>w (ε,μ))) :
    generatedSymbol α (fun _=>1) K (momentumChar n 0)=0 := by
  rw [generatedSymbol,zero_conditional_source n hα w hw K hK,smul_smul]
  have ha : (α:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (ne_of_gt hα)
  have he : (α:ℂ)^2*(α:ℂ)⁻¹=α:=by field_simp
  rw [he,sub_self]

/-- Multiplicative form for cancellation through complete nonzero fine
fibers. No inverse of a zero Maxwell eigenvalue occurs. -/
theorem zero_conditional_det_factor (n : ℕ) {α : ℝ} (hα : 0<α)
    (D : Corner × Fin 4 → ℂ) (hD : ∀e,0<D e)
    (K : AddChar (Site 4 (doubleIndex n)) ℂ → Matrix (Fin 4) (Fin 4) ℂ)
    (hK : ∀ε : Corner,K (momentumChar (doubleIndex n) (aliasMomentum n 0 ε))=
      if ε=0 then 0 else modePrecision
        (modeGradient (fun _=>1) (momentumChar (doubleIndex n) (aliasMomentum n 0 ε)))
        (fun μ=>(D (ε,μ))⁻¹)) :
    (cellConditional (momentumChar n 0) α (fun _=>1) K).det*
      (∏ε : NonzeroCorner,modeDetFactor
        (modeGradient (fun _=>1) (momentumChar (doubleIndex n) (aliasMomentum n 0 ε.val)))
        (fun μ=>D (ε.val,μ)))=(α:ℂ)^4/16 := by
  let w:=fun e : Corner × Fin 4=>(D e)⁻¹
  let P:=∏ε : NonzeroCorner,∏μ : Fin 4,D (ε.val,μ)
  have hf : (∏ε : NonzeroCorner,modeDetFactor
        (modeGradient (fun _=>1) (momentumChar (doubleIndex n) (aliasMomentum n 0 ε.val)))
        (fun μ=>D (ε.val,μ)))=
      (∏ε : NonzeroCorner,aliasGaugeWeight n 0 (fun _=>1) w ε.val)*P := by
    simp_rw [modeDetFactor_eq _ _ (fun μ=>ne_of_gt (hD _))]
    rw [prod_mul_distrib]
    dsimp only [aliasGaugeWeight,w,P]
    ring
  have hcancel : (∏ε : NonzeroCorner,∏μ : Fin 4,w (ε.val,μ))*P=1 := by
    dsimp only [P,w]
    rw [←prod_mul_distrib]
    apply prod_eq_one
    intro ε _
    rw [←prod_mul_distrib]
    apply prod_eq_one
    intro μ _
    exact inv_mul_cancel₀ (ne_of_gt (hD _))
  have h:=zero_conditional_determinant n hα w (fun e=>inv_pos.mpr (hD e)) K hK
  calc
    _=((∏ε : NonzeroCorner,aliasGaugeWeight n 0 (fun _=>1) w ε.val)*
        (cellConditional (momentumChar n 0) α (fun _=>1) K).det)*P:=by rw [hf];ring
    _=((α:ℂ)^4/16*(∏ε : NonzeroCorner,∏μ : Fin 4,w (ε.val,μ)))*P:=by rw [h]
    _=(α:ℂ)^4/16*((∏ε : NonzeroCorner,∏μ : Fin 4,w (ε.val,μ))*P):=by ring
    _=_:=by rw [hcancel,mul_one]

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedHarmonicReference
