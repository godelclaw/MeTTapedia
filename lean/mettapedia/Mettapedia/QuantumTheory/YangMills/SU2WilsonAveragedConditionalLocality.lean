import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedGaussianAnalytic
import Mettapedia.ProbabilityTheory.LocalizedResolvent
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedEntropyLocality

/-!
# Spatial decay of the actual generated conditional Gaussian inverse

The next rooted conditional matrix has upper quadratic rate `5*alpha/4`,
uniformly in volume, elimination depth and compatible constant Cartan
background. The earlier lower rate is also uniform in depth. At alpha=4,
the spatially localized generated precision, its exact restriction to free
links and the local averaging penalty give an explicit weighted row bound.
The finite localized-resolvent argument then gives positive spatial decay
of the actual conditional inverse, with constants fixed before volume and
depth. Rooted coordinates are placed in their actual ancestor cells on the
current coarse torus, using its circle sup pseudometric.

Write gamma=uniformConditionalRate(4), eta0=precisionDecayRate/2 and

`C = 2*10^10*exponentialVolumeBound(4,eta0)
     +49*exp(4*(eta0+1))*exponentialVolumeBound(4,1)`.

For q=1-gamma/6 the rate is
`lambda=eta0*(-log q)/(2*(log(1+C/6)-log q))>0`.
Inverse entries are bounded by `(2/gamma)*exp(-lambda*d)`, and the
half-rate weighted row bound is
`(98/gamma)*exponentialVolumeBound(4,lambda/2)`. Arbitrary separated
linear sources obey the corresponding bound with their counting-sum norms.

The actual operator dictionary retains the nonresonant charged-background
premise. A separate exact identity-background theorem includes the physical
harmonic zero. Other resonant backgrounds remain a dictionary obligation.
These are inverse-form and source estimates for the actual Haar tangent,
before choosing a real or complex Gaussian covariance normalization. They
do not assert decay of the full massless covariance, nor a nonlinear Haar
covariance estimate or a positive finite-temperature reserve.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Finset Matrix Filter
open scoped Classical Topology ComplexOrder Matrix Matrix.Norms.L2Operator
namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedConditionalLocality
open StrongCouplingCrossing WilsonDyadicGeometry MaxwellAveragedBackground MaxwellAveragedBackgroundSoft
open SU2WilsonAveragedRooted SU2WilsonAveragedRootedHistory SU2WilsonAveragedGaussian
open SU2WilsonAveragedSchur SU2WilsonAveragedStiffness SU2WilsonAveragedResolvent
open SU2WilsonAveragedAlias SU2WilsonAveragedFourier SU2WilsonAveragedCartanJets SU2WilsonAveragedHaarFrames
open Mettapedia.ProbabilityTheory.GaussianQuadraticElimination

lemma eliminatedPrecision_upper (n : ℕ) (α : ℝ) (ζ : Fin 4 → ℂ)
    (A : Matrix (Link 4 (doubleIndex n)) (Link 4 (doubleIndex n)) ℂ)
    (hH : (conditionalPrecision n α ζ A).PosDef) (v : Link 4 n → ℂ) :
    quadratic (eliminatedPrecision n α ζ A) v≤α*mass v := by
  let Q:=rootBlockMatrix n ζ
  let H:=conditionalPrecision n α ζ A
  have hn : 0≤quadratic H⁻¹ (Q.conjTranspose *ᵥ v):=
    (Complex.nonneg_iff.mp (hH.inv.posSemidef.dotProduct_mulVec_nonneg _)).1
  have hr:=restricted_quadratic Q.conjTranspose H⁻¹ v
  rw [Matrix.conjTranspose_conjTranspose] at hr
  change quadratic (Q*H⁻¹*Q.conjTranspose) v=quadratic H⁻¹ (Q.conjTranspose *ᵥ v) at hr
  unfold eliminatedPrecision quadratic
  simp only [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_sub,dotProduct_smul,
    smul_eq_mul,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    ←Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have hs : (star v ⬝ᵥ v).re=mass v:=by rw [←normSum_eq_dot,Complex.ofReal_re];rfl
  rw [hs]
  change α*mass v-α^2*quadratic (Q*H⁻¹*Q.conjTranspose) v≤α*mass v
  rw [hr]
  nlinarith only [sq_nonneg α,hn,mul_nonneg (sq_nonneg α) hn]

lemma generatedPrecision_upper (n : ℕ) (α : ℝ) (u : ℕ → Fin 4 → ℂ) :
    ∀j (A : Matrix (Link 4 (scaleIndex n (j+1))) (Link 4 (scaleIndex n (j+1))) ℂ),
      (historyPrecision n j α u A).PosDef → ∀v : Link 4 n → ℂ,
      quadratic (generatedPrecision n α u j A) v≤α*mass v := by
  intro j
  induction j with
  | zero=>intro A hH v;exact eliminatedPrecision_upper n α _ A (by simpa only [historyPrecision_zero] using hH) v
  | succ j ih=>
    intro A hH v
    exact ih _ (historyPrecision_eliminated_posDef n j α u A hH) v

lemma generatedConditional_upper {α : ℝ} (hα : 0<α) (n j : ℕ)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ) (a : RootIndex n → ℂ) :
    quadratic (generatedConditional n j α b) a≤(5*α/4)*(∑i,‖a i‖^2) := by
  have hh:=gramMatrix_posDef hα (doubleIndex n) j (fun k μ=>b (k+1) μ) (fun k μ=>hb (k+1) μ)
  rw [gramMatrix_eq_historyPrecision hα.le] at hh
  have hu:=generatedPrecision_upper (doubleIndex n) α (fun k μ=>(b (k+1) μ:ℂ)) j _ hh (extendL n a)
  have hbmass:=mass_block_le (fun μ=>(b 1 μ:ℂ)^2) (fun μ=>by rw [norm_pow,(b 1 μ).norm_coe];norm_num) (extendL n a)
  rw [generatedConditional,conditionalPrecision_quadratic]
  have hx : mass (extendL n a)=∑i,‖a i‖^2:=extend_mass n a
  rw [hx] at hu hbmass
  have hh:=mul_le_mul_of_nonneg_left hbmass hα.le
  nlinarith only [hu,hh]


def rootOrigin (n : ℕ) (i : RootIndex n) : Link 4 n:=origin n 0 i

lemma rootOrigin_dist_le (n : ℕ) (i k : RootIndex n) :
    dist (rootOrigin n i) (rootOrigin n k)≤dist (freeEdge n i) (freeEdge n k) :=
  projectLink_dist_le n 1 _ _

lemma extendMatrix_eq (n : ℕ) :
    extendMatrix n=(1 : Matrix (Link 4 (doubleIndex n)) (Link 4 (doubleIndex n)) ℂ).submatrix id (freeEdge n) := by
  ext e i
  have he:=congrFun (extendMatrix_mulVec n (Pi.single i (1:ℂ))) e
  simp only [Matrix.mulVec_single_one,Matrix.col_apply,extendL_apply] at he
  rw [he]
  by_cases ht : WilsonBlockGauge.IsTree e
  · rw [extendFree_tree n _ e ht]
    have hne : e≠freeEdge n i:=by intro h;exact freeEdge_not_tree n i (h ▸ ht)
    simp only [Matrix.submatrix_apply,Matrix.one_apply,Function.id_def,ite_eq_right hne]
  · obtain ⟨k,rfl⟩:=freeEdge_surjective n e ht
    rw [extendFree_freeEdge]
    simp only [Matrix.submatrix_apply,Function.id_def,Matrix.one_apply,Pi.single_apply,
      (freeEdge_injective n).eq_iff]

lemma restricted_eq_submatrix (n : ℕ)
    (A : Matrix (Link 4 (doubleIndex n)) (Link 4 (doubleIndex n)) ℂ) :
    (extendMatrix n).conjTranspose*A*extendMatrix n=A.submatrix (freeEdge n) (freeEdge n) := by
  rw [extendMatrix_eq,Matrix.conjTranspose_submatrix,Matrix.conjTranspose_one]
  change (1 : Matrix (Link 4 (doubleIndex n)) (Link 4 (doubleIndex n)) ℂ).submatrix
    (freeEdge n) (Equiv.refl _) * A *
    (1 : Matrix (Link 4 (doubleIndex n)) (Link 4 (doubleIndex n)) ℂ).submatrix
    (Equiv.refl _) (freeEdge n)=_
  rw [Matrix.one_submatrix_mul,Matrix.mul_submatrix_one]
  rfl

lemma rootBlockMatrix_zero (n : ℕ) (u : Fin 4 → ℂ) (l : Link 4 n) (i : RootIndex n)
    (hi : 2<dist (rootOrigin n i) l) : rootBlockMatrix n (fun μ=>(u μ)^2) l i=0 := by
  have hz:=mismatch_single_zero n 0 (fun _ μ=>u μ) i l hi
  have he:=congrFun (penaltyMatrix_mulVec n 0 (fun _ μ=>u μ) (Pi.single i (1:ℂ))) l
  simp only [penaltyMatrix_zero,Matrix.mulVec_single_one,Matrix.col_apply,Matrix.neg_apply,penaltyL] at he
  exact neg_eq_zero.mp (he.trans hz)

def softGram (n : ℕ) (u : Fin 4 → ℂ) : Matrix (RootIndex n) (RootIndex n) ℂ:=
  (rootBlockMatrix n (fun μ=>(u μ)^2)).conjTranspose*rootBlockMatrix n (fun μ=>(u μ)^2)

lemma softGram_range (n : ℕ) (u : Fin 4 → ℂ) (i k : RootIndex n)
    (h : 4<dist (rootOrigin n i) (rootOrigin n k)) : softGram n u i k=0 := by
  rw [softGram,Matrix.mul_apply]
  apply sum_eq_zero
  intro l _
  by_cases hi : 2<dist (rootOrigin n i) l
  · rw [Matrix.conjTranspose_apply,rootBlockMatrix_zero n u l i hi,star_zero,zero_mul]
  · have hk : 2<dist (rootOrigin n k) l:=by
      have ht:=dist_triangle (rootOrigin n i) l (rootOrigin n k)
      rw [dist_comm l (rootOrigin n k)] at ht
      have hh:=le_of_not_gt hi
      linarith
    rw [rootBlockMatrix_zero n u l k hk,mul_zero]

lemma softGram_norm_le (n : ℕ) (u : Fin 4 → ℂ) (hu : ∀μ,‖u μ‖=1) :
    ‖softGram n u‖≤1/4 := by
  apply Mettapedia.ProbabilityTheory.FiniteRangeResolvent.norm_le_of_quadratic _
    (Matrix.isHermitian_conjTranspose_mul_self _) (by norm_num)
  intro a
  have hg : quadratic (softGram n u) a=mass (block (fun μ=>(u μ)^2) (extendL n a)) := by
    simp only [quadratic,softGram,Mettapedia.ProbabilityTheory.GaussianMatrixIntegral.gram_quadratic,
      Complex.ofReal_re,rootBlockMatrix_mulVec,blockL_apply]
    rfl
  change |quadratic (softGram n u) a|≤_
  rw [hg,abs_of_nonneg (mass_nonneg _)]
  have hm:=mass_block_le (fun μ=>(u μ)^2) (fun μ=>by rw [norm_pow,hu];norm_num) (extendL n a)
  rw [show mass (extendL n a)=∑i,‖a i‖^2 from extend_mass n a] at hm
  exact hm

lemma softGram_entry_le (n : ℕ) (u : Fin 4 → ℂ) (hu : ∀μ,‖u μ‖=1) (i k : RootIndex n) :
    ‖softGram n u i k‖≤1/4 :=
  (Mettapedia.ProbabilityTheory.FiniteRangeResolvent.entry_norm_le _ i k).trans (softGram_norm_le n u hu)

lemma softGram_weighted_row (n : ℕ) (u : Fin 4 → ℂ) (hu : ∀μ,‖u μ‖=1) {η : ℝ} (hη : 0≤η) (i : RootIndex n) :
    (∑k,Real.exp (η*dist (rootOrigin n i) (rootOrigin n k))*‖softGram n u i k‖)≤
      (49/4:ℝ)*Real.exp (4*(η+1))*exponentialVolumeBound 4 1 := by
  have he (k : RootIndex n) :
      Real.exp (η*dist (rootOrigin n i) (rootOrigin n k))*‖softGram n u i k‖≤
      (1/4:ℝ)*Real.exp (4*(η+1))*Real.exp (-dist (rootOrigin n i) (rootOrigin n k)) := by
    by_cases hd : 4<dist (rootOrigin n i) (rootOrigin n k)
    · rw [softGram_range n u i k hd,norm_zero,mul_zero]
      positivity
    · have hd':=le_of_not_gt hd
      have hx : Real.exp (η*dist (rootOrigin n i) (rootOrigin n k))≤
          Real.exp (4*(η+1))*Real.exp (-dist (rootOrigin n i) (rootOrigin n k)) := by
        rw [←Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith only [hd',hη,mul_nonneg hη (show 0≤4-dist (rootOrigin n i) (rootOrigin n k) by linarith)]
      calc
        _≤Real.exp (η*dist (rootOrigin n i) (rootOrigin n k))*(1/4):=
          mul_le_mul_of_nonneg_left (softGram_entry_le n u hu i k) (Real.exp_nonneg _)
        _≤_:=by nlinarith only [hx]
  calc
    _≤∑k,(1/4:ℝ)*Real.exp (4*(η+1))*Real.exp (-dist (rootOrigin n i) (rootOrigin n k)) :=sum_le_sum (fun k _=>he k)
    _=((1/4:ℝ)*Real.exp (4*(η+1)))*(∑k,Real.exp (-dist (rootOrigin n i) (rootOrigin n k))) :=by rw [mul_sum]
    _≤((1/4:ℝ)*Real.exp (4*(η+1)))*(49*exponentialVolumeBound 4 1) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [neg_one_mul,rootOrigin,SU2WilsonAveragedPressure.noiseMultiplicity,Nat.cast_ofNat,NoiseIndex] using
        SU2WilsonAveragedEntropyLocality.sum_exp_origins (by norm_num : (0:ℝ)<1) n 0 (rootOrigin n i)
    _=_:=by ring


open Mettapedia.ProbabilityTheory.LocalizedResolvent
open SU2WilsonAveragedGaussianAnalytic

def precisionRowRate : ℝ:=precisionDecayRate/2

def precisionRowConstant : ℝ:=2*10^10*exponentialVolumeBound 4 precisionRowRate

def conditionalRowConstant : ℝ:=precisionRowConstant+
  49*Real.exp (4*(precisionRowRate+1))*exponentialVolumeBound 4 1

lemma precisionRowRate_pos : 0<precisionRowRate:=by
  exact half_pos precisionDecayRate_pos

lemma conditionalRowConstant_nonneg : 0≤conditionalRowConstant:=by
  unfold conditionalRowConstant precisionRowConstant exponentialVolumeBound
  positivity

lemma conditional_weighted_row (n : ℕ) (u : Fin 4 → ℂ) (hu : ∀μ,‖u μ‖=1)
    (A : Matrix (Link 4 (doubleIndex n)) (Link 4 (doubleIndex n)) ℂ)
    (hA : WeightedRows A precisionRowRate precisionRowConstant) (i : RootIndex n) :
    (∑k,Real.exp (precisionRowRate*dist (rootOrigin n i) (rootOrigin n k))*
      ‖conditionalPrecision n 4 (fun μ=>(u μ)^2) A i k‖)≤conditionalRowConstant := by
  let : PseudoMetricSpace (RootIndex n):=PseudoMetricSpace.induced (rootOrigin n) inferInstance
  have hr : WeightedRows (A.submatrix (freeEdge n) (freeEdge n)) precisionRowRate precisionRowConstant :=
    weightedRows_restrict (freeEdge n) (freeEdge_injective n) (rootOrigin_dist_le n) precisionRowRate_pos.le hA
  have hs : WeightedRows ((4:ℂ) • softGram n u) precisionRowRate
      (49*Real.exp (4*(precisionRowRate+1))*exponentialVolumeBound 4 1) := by
    intro k
    have hh:=softGram_weighted_row n u hu precisionRowRate_pos.le k
    calc
      _=4*(∑l,Real.exp (precisionRowRate*dist (rootOrigin n k) (rootOrigin n l))*‖softGram n u k l‖) := by
        simp only [Matrix.smul_apply,norm_smul,show ‖(4:ℂ)‖=(4:ℝ) by norm_num,mul_sum]
        apply sum_congr rfl
        intro l _
        change Real.exp (precisionRowRate*dist (rootOrigin n k) (rootOrigin n l))*(4*‖softGram n u k l‖)=_
        ring
      _≤4*((49/4:ℝ)*Real.exp (4*(precisionRowRate+1))*exponentialVolumeBound 4 1) :=
        mul_le_mul_of_nonneg_left hh (by norm_num)
      _=_:=by ring
  change (∑k,Real.exp (precisionRowRate*dist i k)*
    ‖conditionalPrecision n 4 (fun μ=>(u μ)^2) A i k‖)≤_
  simp only [conditionalPrecision,restricted_eq_submatrix,Complex.ofReal_ofNat]
  exact weightedRows_add hr hs i

lemma uniformConditionalRate_lt_six : uniformConditionalRate 4<6 := by
  rw [uniformConditionalRate_eq (by norm_num : (0:ℝ)<4)]
  have hp:=Real.two_le_pi
  apply (div_lt_iff₀ (by positivity)).mpr
  nlinarith [sq_nonneg (Real.pi-2)]

def conditionalInverseRate : ℝ:=
  inverseDecayRate (uniformConditionalRate 4) 6 precisionRowRate conditionalRowConstant

lemma conditionalInverseRate_pos : 0<conditionalInverseRate :=
  inverseDecayRate_pos (uniformConditionalRate_pos (by norm_num)) uniformConditionalRate_lt_six
    precisionRowRate_pos conditionalRowConstant_nonneg

lemma generatedConditional_inverse_of_rows (n j : ℕ) (b : ℕ → Fin 4 → Circle)
    (hb : ∀k μ,(b (k+1) μ)^2=b k μ)
    (hA : WeightedRows
      (generatedPrecision (doubleIndex n) 4 (fun k μ=>(b (k+1) μ:ℂ)) j
        (maxwellPrecision (scaleIndex (doubleIndex n) (j+1)) (fun μ=>(b (j+2) μ:ℂ)^2)))
      precisionRowRate precisionRowConstant) (i k : RootIndex n) :
    ‖(generatedConditional n j 4 b)⁻¹ i k‖≤
      (2/uniformConditionalRate 4)*Real.exp (-conditionalInverseRate*dist (rootOrigin n i) (rootOrigin n k)) := by
  let : PseudoMetricSpace (RootIndex n):=PseudoMetricSpace.induced (rootOrigin n) inferInstance
  apply Mettapedia.ProbabilityTheory.LocalizedResolvent.inverse_entry_exponential _
    (generatedConditional_posDef (by norm_num) n j b hb)
    (uniformConditionalRate_pos (by norm_num)) uniformConditionalRate_lt_six
    precisionRowRate_pos.le conditionalRowConstant_nonneg
    (fun a=>generated_conditional_lower (by norm_num) n j b hb a) _ _ i k
  · intro a
    have hu:=generatedConditional_upper (by norm_num : (0:ℝ)<4) n j b hb a
    have hm : 0≤∑i,‖a i‖^2:=sum_nonneg (fun _ _=>sq_nonneg _)
    norm_num only at hu
    linarith
  · exact fun l=>conditional_weighted_row n (fun μ=>(b 1 μ:ℂ)) (fun μ=>(b 1 μ).norm_coe) _ hA l


theorem generatedConditional_inverse_exp_decay (n j : ℕ) (b : ℕ → Fin 4 → Circle)
    (hb : ∀k μ,(b (k+1) μ)^2=b k μ)
    (h0 : ∀ψ : AddChar (Site 4 (doubleIndex n)) ℂ,
      SU2WilsonAveragedGaugeCoordinates.modeGradient (fun μ=>(b 1 μ:ℂ)^2) ψ≠0)
    (i k : RootIndex n) :
    ‖(generatedConditional n j 4 b)⁻¹ i k‖≤
      (2/uniformConditionalRate 4)*Real.exp (-conditionalInverseRate*dist (rootOrigin n i) (rootOrigin n k)) := by
  apply generatedConditional_inverse_of_rows n j b hb _ i k
  intro e
  exact generatedPrecision_weighted_row_le (doubleIndex n) (fun k μ=>b (k+1) μ)
    (fun k μ=>hb (k+1) μ) h0 j e

theorem generatedConditional_identity_inverse_exp_decay (n j : ℕ) (i k : RootIndex n) :
    ‖(generatedConditional n j 4 (fun _ _=>1))⁻¹ i k‖≤
      (2/uniformConditionalRate 4)*Real.exp (-conditionalInverseRate*dist (rootOrigin n i) (rootOrigin n k)) := by
  apply generatedConditional_inverse_of_rows n j (fun _ _=>1) (by intros;simp) _ i k
  intro e
  simpa only [Circle.coe_one,one_pow,precisionRowRate,precisionRowConstant] using generatedPrecision_identity_weighted_row_le (doubleIndex n) j e

lemma root_exp_count {a : ℝ} (ha : 0<a) (n : ℕ) (l : Link 4 n) :
    (∑k : RootIndex n,Real.exp (-a*dist l (rootOrigin n k)))≤49*exponentialVolumeBound 4 a := by
  simpa only [NoiseIndex,rootOrigin,SU2WilsonAveragedPressure.noiseMultiplicity,Nat.cast_ofNat] using
    SU2WilsonAveragedEntropyLocality.sum_exp_origins ha n 0 l

lemma inverse_weighted_row_of_entries (n : ℕ) (A : Matrix (RootIndex n) (RootIndex n) ℂ)
    (he : ∀i k,‖A i k‖≤(2/uniformConditionalRate 4)*
      Real.exp (-conditionalInverseRate*dist (rootOrigin n i) (rootOrigin n k))) (i : RootIndex n) :
    (∑k,Real.exp ((conditionalInverseRate/2)*dist (rootOrigin n i) (rootOrigin n k))*‖A i k‖)≤
      (98/uniformConditionalRate 4)*exponentialVolumeBound 4 (conditionalInverseRate/2) := by
  have hentry (k : RootIndex n) :
      Real.exp ((conditionalInverseRate/2)*dist (rootOrigin n i) (rootOrigin n k))*‖A i k‖≤
      (2/uniformConditionalRate 4)*Real.exp (-(conditionalInverseRate/2)*dist (rootOrigin n i) (rootOrigin n k)) := by
    calc
      _≤Real.exp ((conditionalInverseRate/2)*dist (rootOrigin n i) (rootOrigin n k))*
        ((2/uniformConditionalRate 4)*Real.exp (-conditionalInverseRate*dist (rootOrigin n i) (rootOrigin n k))) :=
        mul_le_mul_of_nonneg_left (he i k) (Real.exp_nonneg _)
      _=_:=by rw [mul_left_comm,←Real.exp_add];congr 2;ring
  calc
    _≤∑k,(2/uniformConditionalRate 4)*Real.exp (-(conditionalInverseRate/2)*dist (rootOrigin n i) (rootOrigin n k)) :=sum_le_sum (fun k _=>hentry k)
    _=(2/uniformConditionalRate 4)*(∑k,Real.exp (-(conditionalInverseRate/2)*dist (rootOrigin n i) (rootOrigin n k))) :=by rw [mul_sum]
    _≤(2/uniformConditionalRate 4)*(49*exponentialVolumeBound 4 (conditionalInverseRate/2)) :=
      mul_le_mul_of_nonneg_left (root_exp_count (half_pos conditionalInverseRate_pos) n (rootOrigin n i))
        (div_nonneg (by norm_num) (uniformConditionalRate_pos (by norm_num)).le)
    _=_:=by ring

theorem generatedConditional_inverse_weighted_row (n j : ℕ) (b : ℕ → Fin 4 → Circle)
    (hb : ∀k μ,(b (k+1) μ)^2=b k μ)
    (h0 : ∀ψ : AddChar (Site 4 (doubleIndex n)) ℂ,
      SU2WilsonAveragedGaugeCoordinates.modeGradient (fun μ=>(b 1 μ:ℂ)^2) ψ≠0) (i : RootIndex n) :
    (∑k,Real.exp ((conditionalInverseRate/2)*dist (rootOrigin n i) (rootOrigin n k))*
      ‖(generatedConditional n j 4 b)⁻¹ i k‖)≤
      (98/uniformConditionalRate 4)*exponentialVolumeBound 4 (conditionalInverseRate/2) :=
  inverse_weighted_row_of_entries n _ (generatedConditional_inverse_exp_decay n j b hb h0) i

theorem generatedConditional_identity_inverse_weighted_row (n j : ℕ) (i : RootIndex n) :
    (∑k,Real.exp ((conditionalInverseRate/2)*dist (rootOrigin n i) (rootOrigin n k))*
      ‖(generatedConditional n j 4 (fun _ _=>1))⁻¹ i k‖)≤
      (98/uniformConditionalRate 4)*exponentialVolumeBound 4 (conditionalInverseRate/2) :=
  inverse_weighted_row_of_entries n _ (generatedConditional_identity_inverse_exp_decay n j) i

/-- An inverse-form source estimate, before choosing a real or complex
Gaussian covariance convention. No nonlinear Haar covariance is inferred. -/
theorem generatedConditional_source_decay (n j : ℕ) (b : ℕ → Fin 4 → Circle)
    (hb : ∀k μ,(b (k+1) μ)^2=b k μ)
    (h0 : ∀ψ : AddChar (Site 4 (doubleIndex n)) ℂ,
      SU2WilsonAveragedGaugeCoordinates.modeGradient (fun μ=>(b 1 μ:ℂ)^2) ψ≠0)
    (v w : RootIndex n → ℂ) (D : ℝ)
    (hsep : ∀i k,v i≠0 → w k≠0 → D≤dist (rootOrigin n i) (rootOrigin n k)) :
    ‖star v ⬝ᵥ ((generatedConditional n j 4 b)⁻¹ *ᵥ w)‖≤
      (2/uniformConditionalRate 4)*Real.exp (-conditionalInverseRate*D)*
      (∑i,‖v i‖)*(∑k,‖w k‖) := by
  let : PseudoMetricSpace (RootIndex n):=PseudoMetricSpace.induced (rootOrigin n) inferInstance
  exact bilinear_bound_of_entries _
    (div_nonneg (by norm_num) (uniformConditionalRate_pos (by norm_num)).le)
    conditionalInverseRate_pos.le (generatedConditional_inverse_exp_decay n j b hb h0) v w hsep

theorem generatedConditional_identity_source_decay (n j : ℕ) (v w : RootIndex n → ℂ) (D : ℝ)
    (hsep : ∀i k,v i≠0 → w k≠0 → D≤dist (rootOrigin n i) (rootOrigin n k)) :
    ‖star v ⬝ᵥ ((generatedConditional n j 4 (fun _ _=>1))⁻¹ *ᵥ w)‖≤
      (2/uniformConditionalRate 4)*Real.exp (-conditionalInverseRate*D)*
      (∑i,‖v i‖)*(∑k,‖w k‖) := by
  let : PseudoMetricSpace (RootIndex n):=PseudoMetricSpace.induced (rootOrigin n) inferInstance
  exact bilinear_bound_of_entries _
    (div_nonneg (by norm_num) (uniformConditionalRate_pos (by norm_num)).le)
    conditionalInverseRate_pos.le (generatedConditional_identity_inverse_exp_decay n j) v w hsep

#print axioms generatedConditional_inverse_exp_decay
#print axioms generatedConditional_identity_inverse_exp_decay
#print axioms generatedConditional_inverse_weighted_row
#print axioms generatedConditional_identity_inverse_weighted_row
#print axioms generatedConditional_upper
#print axioms generatedConditional_source_decay
#print axioms generatedConditional_identity_source_decay
end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedConditionalLocality
