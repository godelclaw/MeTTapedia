import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedGaussianAnalytic
import Mettapedia.ProbabilityTheory.LocalizedResolvent
import Mettapedia.ProbabilityTheory.GaussianQuadraticMoments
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

The spatial inequalities hold at every compatible Cartan background,
including resonance, by continuity of the actual finite Schur recursion.
Closed-form operator identifications at other resonant backgrounds remain
a separate dictionary obligation. Identity-background corollaries include
the physical harmonic zero of the generated finer precision.
The normalized centered charged reference is the actual product-complex-
Lebesgue Gaussian density with precision `beta*generatedConditional`. Its
real source covariance is the inverse form divided by beta; the complex
conjugated covariance has an additional factor two. Ordered plaquette curl
rows have coefficient sum at most four and radius at most two, giving real
curvature covariance at most `(32/(beta*gamma))*exp(-lambda*(d-4))`.
The centered beta-normalized charged quadratic Wilson energy obeys the
beta-independent bound `((32/gamma)*exp(-lambda*(d-4)))^2`. Its factor
one half agrees with the proved charged Wilson tangent row norm.
Shifted-square bounds retain the contribution from the retained means.
The identity-background matrix is real at every depth. Its normalized real
law supplies the neutral component. The product of this law and the charged
law has centered quadratic curvature energy covariance bounded by
`(3/2)*((32/gamma)*exp(-lambda*(d-4)))^2`, uniformly in beta, volume, depth
and compatible Cartan background. Exact Schur marginal transport applies
to the normalized actual charged history, retaining its generated interaction.
These are exact quadratic-reference expectations. They do not assert decay
of the full massless covariance, a nonlinear Haar covariance estimate, or
a positive finite-temperature reserve.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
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
    (i k : RootIndex n) :
    ‖(generatedConditional n j 4 b)⁻¹ i k‖≤
      (2/uniformConditionalRate 4)*Real.exp (-conditionalInverseRate*dist (rootOrigin n i) (rootOrigin n k)) := by
  apply generatedConditional_inverse_of_rows n j b hb _ i k
  intro e
  exact generatedPrecision_weighted_row_le (doubleIndex n) (fun k μ=>b (k+1) μ)
    (fun k μ=>hb (k+1) μ) j e

theorem generatedConditional_identity_inverse_exp_decay (n j : ℕ) (i k : RootIndex n) :
    ‖(generatedConditional n j 4 (fun _ _=>1))⁻¹ i k‖≤
      (2/uniformConditionalRate 4)*Real.exp (-conditionalInverseRate*dist (rootOrigin n i) (rootOrigin n k)) := by
  exact generatedConditional_inverse_exp_decay n j (fun _ _=>1) (by intros;simp) i k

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
    (i : RootIndex n) :
    (∑k,Real.exp ((conditionalInverseRate/2)*dist (rootOrigin n i) (rootOrigin n k))*
      ‖(generatedConditional n j 4 b)⁻¹ i k‖)≤
      (98/uniformConditionalRate 4)*exponentialVolumeBound 4 (conditionalInverseRate/2) :=
  inverse_weighted_row_of_entries n _ (generatedConditional_inverse_exp_decay n j b hb) i

theorem generatedConditional_identity_inverse_weighted_row (n j : ℕ) (i : RootIndex n) :
    (∑k,Real.exp ((conditionalInverseRate/2)*dist (rootOrigin n i) (rootOrigin n k))*
      ‖(generatedConditional n j 4 (fun _ _=>1))⁻¹ i k‖)≤
      (98/uniformConditionalRate 4)*exponentialVolumeBound 4 (conditionalInverseRate/2) :=
  inverse_weighted_row_of_entries n _ (generatedConditional_identity_inverse_exp_decay n j) i

/-- An inverse-form source estimate, before choosing a real or complex
Gaussian covariance convention. No nonlinear Haar covariance is inferred. -/
theorem generatedConditional_source_decay (n j : ℕ) (b : ℕ → Fin 4 → Circle)
    (hb : ∀k μ,(b (k+1) μ)^2=b k μ)
    (v w : RootIndex n → ℂ) (D : ℝ)
    (hsep : ∀i k,v i≠0 → w k≠0 → D≤dist (rootOrigin n i) (rootOrigin n k)) :
    ‖star v ⬝ᵥ ((generatedConditional n j 4 b)⁻¹ *ᵥ w)‖≤
      (2/uniformConditionalRate 4)*Real.exp (-conditionalInverseRate*D)*
      (∑i,‖v i‖)*(∑k,‖w k‖) := by
  let : PseudoMetricSpace (RootIndex n):=PseudoMetricSpace.induced (rootOrigin n) inferInstance
  exact bilinear_bound_of_entries _
    (div_nonneg (by norm_num) (uniformConditionalRate_pos (by norm_num)).le)
    conditionalInverseRate_pos.le (generatedConditional_inverse_exp_decay n j b hb) v w hsep

theorem generatedConditional_identity_source_decay (n j : ℕ) (v w : RootIndex n → ℂ) (D : ℝ)
    (hsep : ∀i k,v i≠0 → w k≠0 → D≤dist (rootOrigin n i) (rootOrigin n k)) :
    ‖star v ⬝ᵥ ((generatedConditional n j 4 (fun _ _=>1))⁻¹ *ᵥ w)‖≤
      (2/uniformConditionalRate 4)*Real.exp (-conditionalInverseRate*D)*
      (∑i,‖v i‖)*(∑k,‖w k‖) := by
  let : PseudoMetricSpace (RootIndex n):=PseudoMetricSpace.induced (rootOrigin n) inferInstance
  exact bilinear_bound_of_entries _
    (div_nonneg (by norm_num) (uniformConditionalRate_pos (by norm_num)).le)
    conditionalInverseRate_pos.le (generatedConditional_identity_inverse_exp_decay n j) v w hsep


/-! ## Normalized conditional Gaussian expectations -/

open _root_.MeasureTheory _root_.ProbabilityTheory
open Mettapedia.ProbabilityTheory.GaussianQuadraticMoments

/-- Centered charged conditional reference, with its actual Lebesgue normalization. -/
def conditionalGaussianLaw (n j : ℕ) (β : ℝ) (b : ℕ → Fin 4 → Circle) :
    Measure (RootIndex n → ℂ):=law (β • generatedConditional n j 4 b)

lemma conditionalGaussian_isProbability (n j : ℕ) {β : ℝ} (hβ : 0<β)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ) :
    IsProbabilityMeasure (conditionalGaussianLaw n j β b) :=
  isProbability_law _ ((generatedConditional_posDef (by norm_num) n j b hb).smul hβ)

theorem conditionalGaussian_mgf_source (n j : ℕ) {β : ℝ} (hβ : 0<β)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ)
    (v : RootIndex n → ℂ) (t : ℝ) :
    mgf (source v) (conditionalGaussianLaw n j β b) t=
      Real.exp (quadratic (generatedConditional n j 4 b)⁻¹ v*t^2/(2*β)) :=
  mgf_source_scaled _ (generatedConditional_posDef (by norm_num) n j b hb) hβ v t

theorem conditionalGaussian_covariance_source (n j : ℕ) {β : ℝ} (hβ : 0<β)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ)
    (v w : RootIndex n → ℂ) :
    covariance (source v) (source w) (conditionalGaussianLaw n j β b)=
      (star v ⬝ᵥ ((generatedConditional n j 4 b)⁻¹ *ᵥ w)).re/β :=
  covariance_source_scaled _ (generatedConditional_posDef (by norm_num) n j b hb) hβ v w

/-- The spatial constants precede volume, depth and every compatible Cartan background.
`D` can be nonpositive, so coincident and nearby sources are included. -/
theorem conditionalGaussian_source_decay (n j : ℕ) {β : ℝ} (hβ : 0<β)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ)
    (v w : RootIndex n → ℂ) (D : ℝ)
    (hsep : ∀i k,v i≠0 → w k≠0 → D≤dist (rootOrigin n i) (rootOrigin n k)) :
    ‖covariance (source v) (source w) (conditionalGaussianLaw n j β b)‖≤
      (2/(β*uniformConditionalRate 4))*Real.exp (-conditionalInverseRate*D)*
        (∑i,‖v i‖)*(∑k,‖w k‖) := by
  rw [conditionalGaussian_covariance_source n j hβ b hb,norm_div,Real.norm_of_nonneg hβ.le]
  calc
    _≤‖star v ⬝ᵥ ((generatedConditional n j 4 b)⁻¹ *ᵥ w)‖/β :=
      div_le_div_of_nonneg_right (by simpa only [Real.norm_eq_abs] using Complex.abs_re_le_norm (star v ⬝ᵥ ((generatedConditional n j 4 b)⁻¹ *ᵥ w))) hβ.le
    _≤((2/uniformConditionalRate 4)*Real.exp (-conditionalInverseRate*D)*(∑i,‖v i‖)*(∑k,‖w k‖))/β :=
      div_le_div_of_nonneg_right (generatedConditional_source_decay n j b hb v w D hsep) hβ.le
    _=_:=by simp only [div_eq_mul_inv,mul_inv];ring

/-- Complex charged tests have twice the real covariance. -/
theorem conditionalGaussian_complexSource_decay (n j : ℕ) {β : ℝ} (hβ : 0<β)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ)
    (v w : RootIndex n → ℂ) (D : ℝ)
    (hsep : ∀i k,v i≠0 → w k≠0 → D≤dist (rootOrigin n i) (rootOrigin n k)) :
    ‖∫z,complexSource v z*star (complexSource w z) ∂conditionalGaussianLaw n j β b‖≤
      (4/(β*uniformConditionalRate 4))*Real.exp (-conditionalInverseRate*D)*
        (∑i,‖v i‖)*(∑k,‖w k‖) := by
  change ‖∫z,complexSource v z*star (complexSource w z) ∂law (β • generatedConditional n j 4 b)‖≤_
  rw [integral_complexSource_mul_conj_scaled _ (generatedConditional_posDef (by norm_num) n j b hb) hβ,
    norm_mul,Complex.norm_real,Real.norm_of_nonneg (div_nonneg (by norm_num) hβ.le)]
  calc
    _≤(2/β)*((2/uniformConditionalRate 4)*Real.exp (-conditionalInverseRate*D)*(∑i,‖v i‖)*(∑k,‖w k‖)) :=
      mul_le_mul_of_nonneg_left (generatedConditional_source_decay n j b hb v w D hsep)
        (div_nonneg (by norm_num) hβ.le)
    _=_:=by simp only [div_eq_mul_inv,mul_inv];ring

theorem conditionalGaussian_square_decay (n j : ℕ) {β : ℝ} (hβ : 0<β)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ)
    (v w : RootIndex n → ℂ) (D : ℝ)
    (hsep : ∀i k,v i≠0 → w k≠0 → D≤dist (rootOrigin n i) (rootOrigin n k)) :
    ‖covariance (fun z=>(source v z)^2) (fun z=>(source w z)^2) (conditionalGaussianLaw n j β b)‖≤
      2*((2/(β*uniformConditionalRate 4))*Real.exp (-conditionalInverseRate*D)*
        (∑i,‖v i‖)*(∑k,‖w k‖))^2 := by
  have he : covariance (fun z=>(source v z)^2) (fun z=>(source w z)^2) (conditionalGaussianLaw n j β b)=
      2*(covariance (source v) (source w) (conditionalGaussianLaw n j β b))^2 := by
    rw [conditionalGaussian_covariance_source n j hβ b hb]
    change covariance (fun z=>(source v z)^2) (fun z=>(source w z)^2) (law (β • generatedConditional n j 4 b))=_
    rw [covariance_source_sq_scaled _ (generatedConditional_posDef (by norm_num) n j b hb) hβ]
    ring
  rw [he,norm_mul,Real.norm_ofNat,norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (conditionalGaussian_source_decay n j hβ b hb v w D hsep) 2) (by norm_num)

/-- An explicit retained mean contributes at the slower linear decay rate. -/
theorem conditionalGaussian_shift_square_decay (n j : ℕ) {β : ℝ} (hβ : 0<β)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ)
    (v w : RootIndex n → ℂ) (a c D : ℝ)
    (hsep : ∀i k,v i≠0 → w k≠0 → D≤dist (rootOrigin n i) (rootOrigin n k)) :
    let R:=(2/(β*uniformConditionalRate 4))*Real.exp (-conditionalInverseRate*D)*(∑i,‖v i‖)*(∑k,‖w k‖)
    ‖covariance (fun z=>(source v z+a)^2) (fun z=>(source w z+c)^2) (conditionalGaussianLaw n j β b)‖≤
      2*R^2+4*|a*c| * R := by
  dsimp only
  have he : covariance (fun z=>(source v z+a)^2) (fun z=>(source w z+c)^2) (conditionalGaussianLaw n j β b)=
      covariance (fun z=>(source v z)^2) (fun z=>(source w z)^2) (conditionalGaussianLaw n j β b)+
      4*(a*c)*covariance (source v) (source w) (conditionalGaussianLaw n j β b) := by
    rw [conditionalGaussian_covariance_source n j hβ b hb]
    simp only [conditionalGaussianLaw]
    rw [covariance_source_shift_sq_scaled _ (generatedConditional_posDef (by norm_num) n j b hb) hβ,
      covariance_source_sq_scaled _ (generatedConditional_posDef (by norm_num) n j b hb) hβ]
    ring
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add (conditionalGaussian_square_decay n j hβ b hb v w D hsep) ?_)
  rw [norm_mul,norm_mul,Real.norm_ofNat,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (conditionalGaussian_source_decay n j hβ b hb v w D hsep) (mul_nonneg (by norm_num) (abs_nonneg _))


open StrongCouplingCrossing WilsonDyadicGeometry MaxwellAveragedBackground
open SU2WilsonAveragedCartanJets SU2WilsonAveragedGaussian SU2WilsonAveragedResolvent SU2WilsonAveragedFourier SU2WilsonAveragedAlias

/-- The actual charged plaquette row, expressed as a conjugate-linear source. -/
def curvatureSource (n : ℕ) (u : Fin 4 → ℂ) (p : Plaquette 4 (doubleIndex n)) : RootIndex n → ℂ:=
  fun i=>star (rowMatrix n 0 4 (fun _ μ=>u μ) (.inl p) i)

lemma complexSource_curvatureSource (n : ℕ) (u : Fin 4 → ℂ) (p : Plaquette 4 (doubleIndex n))
    (z : RootIndex n → ℂ) :
    complexSource (curvatureSource n u p) z=curlL (fun μ=>(u μ)^2) (extendL n z) p := by
  change (∑i,star (star (rowMatrix n 0 4 (fun _ μ=>u μ) (.inl p) i))*z i)=_
  simp only [star_star]
  exact congrFun (rowMatrix_mulVec n 0 4 (fun _ μ=>u μ) z) (.inl p)

lemma curvatureSource_apply (n : ℕ) (u : Fin 4 → ℂ) (p : Plaquette 4 (doubleIndex n)) (i : RootIndex n) :
    curvatureSource n u p i=star (curlL (fun μ=>(u μ)^2) (extendL n (Pi.single i 1)) p) := by
  have he:=congrArg star (complexSource_curvatureSource n u p (Pi.single i 1))
  simpa only [complexSource,dotProduct_single,mul_one,Pi.star_apply,star_star] using he

lemma extend_basis_row_sum_le (n : ℕ) (e : Link 4 (doubleIndex n)) :
    (∑i : RootIndex n,‖extendL n (Pi.single i 1) e‖)≤1 := by
  by_cases ht : WilsonBlockGauge.IsTree e
  · simp only [extendL_apply,extendFree_tree n _ e ht,norm_zero,sum_const_zero,zero_le_one]
  · obtain ⟨k,rfl⟩:=freeEdge_surjective n e ht
    simp only [extendL_apply,extendFree_freeEdge,Pi.single_apply,apply_ite,norm_one,norm_zero]
    simp

lemma norm_curlAt_le {n : ℕ} (u : Fin 4 → ℂ) (hu : ∀μ,‖u μ‖=1)
    (A : Link 4 n → ℂ) (x : Site 4 n) (μ ν : Fin 4) :
    ‖curlAt (fun μ=>(u μ)^2) A x μ ν‖≤
      ‖A (x,μ)‖+‖A (x+step μ,ν)‖+‖A (x+step ν,μ)‖+‖A (x,ν)‖ := by
  have h1:=norm_sub_le (A (x,μ)+(u μ)^2*A (x+step μ,ν)-(u ν)^2*A (x+step ν,μ)) (A (x,ν))
  have h2:=norm_sub_le (A (x,μ)+(u μ)^2*A (x+step μ,ν)) ((u ν)^2*A (x+step ν,μ))
  have h3:=norm_add_le (A (x,μ)) ((u μ)^2*A (x+step μ,ν))
  simp only [norm_mul,norm_pow,hu,one_pow,one_mul] at h2 h3
  exact (show ‖A (x,μ)+(u μ)^2*A (x+step μ,ν)-(u ν)^2*A (x+step ν,μ)-A (x,ν)‖≤_ from by
    linarith only [h1,h2,h3])

lemma curvatureSource_norm_sum_le (n : ℕ) (u : Fin 4 → ℂ) (hu : ∀μ,‖u μ‖=1)
    (p : Plaquette 4 (doubleIndex n)) : (∑i,‖curvatureSource n u p i‖)≤4 := by
  calc
    _≤∑i : RootIndex n,(‖extendL n (Pi.single i 1) (p.1,p.2.1.1)‖+
      ‖extendL n (Pi.single i 1) (p.1+step p.2.1.1,p.2.1.2)‖+
      ‖extendL n (Pi.single i 1) (p.1+step p.2.1.2,p.2.1.1)‖+
      ‖extendL n (Pi.single i 1) (p.1,p.2.1.2)‖) := by
      apply sum_le_sum
      intro i _
      rw [curvatureSource_apply,norm_star,curlL_apply]
      exact norm_curlAt_le u hu _ _ _ _
    _≤4 := by
      rw [sum_add_distrib,sum_add_distrib,sum_add_distrib]
      linarith only [extend_basis_row_sum_le n (p.1,p.2.1.1),
        extend_basis_row_sum_le n (p.1+step p.2.1.1,p.2.1.2),
        extend_basis_row_sum_le n (p.1+step p.2.1.2,p.2.1.1),extend_basis_row_sum_le n (p.1,p.2.1.2)]

lemma curvatureSource_support (n : ℕ) (u : Fin 4 → ℂ) (p : Plaquette 4 (doubleIndex n))
    (i : RootIndex n) (hi : 2<dist (rootOrigin n i) (projectLink n 1 (p.1,0))) :
    curvatureSource n u p i=0 := by
  unfold curvatureSource
  rw [rowMatrix_zero n 0 4 (fun _ μ=>u μ) (.inl p) i hi,star_zero]

lemma curvatureSource_separation (n : ℕ) (u : Fin 4 → ℂ) (p q : Plaquette 4 (doubleIndex n)) :
    ∀i k,curvatureSource n u p i≠0 → curvatureSource n u q k≠0 →
      dist (projectLink n 1 (p.1,0)) (projectLink n 1 (q.1,0))-4≤dist (rootOrigin n i) (rootOrigin n k) := by
  intro i k hi hk
  have hp : dist (rootOrigin n i) (projectLink n 1 (p.1,0))≤2:=
    le_of_not_gt (fun hh=>hi (curvatureSource_support n u p i hh))
  have hq : dist (rootOrigin n k) (projectLink n 1 (q.1,0))≤2:=
    le_of_not_gt (fun hh=>hk (curvatureSource_support n u q k hh))
  have h1:=dist_triangle (projectLink n 1 (p.1,0)) (rootOrigin n i) (projectLink n 1 (q.1,0))
  have h2:=dist_triangle (rootOrigin n i) (rootOrigin n k) (projectLink n 1 (q.1,0))
  rw [dist_comm (projectLink n 1 (p.1,0)) (rootOrigin n i)] at h1
  linarith only [hp,hq,h1,h2]

/-- Actual ordered Wilson curl rows have four unit-modulus coefficients at most.
No positive-separation premise excludes diagonal or nearby contacts. -/
theorem conditionalGaussian_curvature_decay (n j : ℕ) {β : ℝ} (hβ : 0<β)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ)
    (p q : Plaquette 4 (doubleIndex n)) :
    ‖covariance (fun z=>(curlL (fun μ=>(b 1 μ:ℂ)^2) (extendL n z) p).re)
      (fun z=>(curlL (fun μ=>(b 1 μ:ℂ)^2) (extendL n z) q).re) (conditionalGaussianLaw n j β b)‖≤
      (32/(β*uniformConditionalRate 4))*
        Real.exp (-conditionalInverseRate*(dist (projectLink n 1 (p.1,0)) (projectLink n 1 (q.1,0))-4)) := by
  have he (r : Plaquette 4 (doubleIndex n)) :
      (fun z=>(curlL (fun μ=>(b 1 μ:ℂ)^2) (extendL n z) r).re)=source (curvatureSource n (fun μ=>(b 1 μ:ℂ)) r) := by
    funext z
    rw [←complexSource_curvatureSource]
    rfl
  rw [he p,he q]
  have hn:=curvatureSource_norm_sum_le n (fun μ=>(b 1 μ:ℂ)) (fun μ=>(b 1 μ).norm_coe)
  have hrate : 0≤(2/(β*uniformConditionalRate 4))*
      Real.exp (-conditionalInverseRate*(dist (projectLink n 1 (p.1,0)) (projectLink n 1 (q.1,0))-4)) :=by
    exact mul_nonneg (div_nonneg (by norm_num) (mul_nonneg hβ.le (uniformConditionalRate_pos (by norm_num)).le)) (Real.exp_nonneg _)
  calc
    _≤(2/(β*uniformConditionalRate 4))*
        Real.exp (-conditionalInverseRate*(dist (projectLink n 1 (p.1,0)) (projectLink n 1 (q.1,0))-4))*
        (∑i,‖curvatureSource n (fun μ=>(b 1 μ:ℂ)) p i‖)*(∑i,‖curvatureSource n (fun μ=>(b 1 μ:ℂ)) q i‖) :=
      conditionalGaussian_source_decay n j hβ b hb _ _ _ (curvatureSource_separation n _ p q)
    _≤(2/(β*uniformConditionalRate 4))*
        Real.exp (-conditionalInverseRate*(dist (projectLink n 1 (p.1,0)) (projectLink n 1 (q.1,0))-4))*4*4 := by
      gcongr
      · exact hn p
      · exact hn q
    _=_:=by ring

/-- The centered beta-normalized charged quadratic Wilson plaquette.
The half-norm-square is the charged Wilson tangent normalization. -/
def conditionalGaussianCurvatureEnergy (n j : ℕ) (β : ℝ) (b : ℕ → Fin 4 → Circle)
    (p : Plaquette 4 (doubleIndex n)) (z : RootIndex n → ℂ) : ℝ:=
  (β/2)*(‖curlL (fun μ=>(b 1 μ:ℂ)^2) (extendL n z) p‖^2-
    ∫y,‖curlL (fun μ=>(b 1 μ:ℂ)^2) (extendL n y) p‖^2 ∂conditionalGaussianLaw n j β b)

theorem conditionalGaussian_curvature_energy_covariance (n j : ℕ) {β : ℝ} (hβ : 0<β)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ)
    (p q : Plaquette 4 (doubleIndex n)) :
    covariance (conditionalGaussianCurvatureEnergy n j β b p) (conditionalGaussianCurvatureEnergy n j β b q)
      (conditionalGaussianLaw n j β b)=
      ‖star (curvatureSource n (fun μ=>(b 1 μ:ℂ)) p) ⬝ᵥ
        ((generatedConditional n j 4 b)⁻¹ *ᵥ curvatureSource n (fun μ=>(b 1 μ:ℂ)) q)‖^2 := by
  unfold conditionalGaussianCurvatureEnergy conditionalGaussianLaw
  simp_rw [←complexSource_curvatureSource n (fun μ=>(b 1 μ:ℂ)) p,
    ←complexSource_curvatureSource n (fun μ=>(b 1 μ:ℂ)) q]
  exact covariance_centered_complexSource_energy _ (generatedConditional_posDef (by norm_num) n j b hb) hβ _ _

/-- The centered charged energy bound has no inverse-coupling factor.
Its spatial constants are fixed before beta, volume, depth and flat Cartan background. -/
theorem conditionalGaussian_curvature_energy_decay (n j : ℕ) {β : ℝ} (hβ : 0<β)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ)
    (p q : Plaquette 4 (doubleIndex n)) :
    ‖covariance (conditionalGaussianCurvatureEnergy n j β b p) (conditionalGaussianCurvatureEnergy n j β b q)
      (conditionalGaussianLaw n j β b)‖≤
      ((32/uniformConditionalRate 4)*
        Real.exp (-conditionalInverseRate*(dist (projectLink n 1 (p.1,0)) (projectLink n 1 (q.1,0))-4)))^2 := by
  rw [conditionalGaussian_curvature_energy_covariance n j hβ b hb,Real.norm_of_nonneg (sq_nonneg _)]
  apply pow_le_pow_left₀ (norm_nonneg _)
  have hn:=curvatureSource_norm_sum_le n (fun μ=>(b 1 μ:ℂ)) (fun μ=>(b 1 μ).norm_coe)
  have hrate : 0≤(2/uniformConditionalRate 4)*
      Real.exp (-conditionalInverseRate*(dist (projectLink n 1 (p.1,0)) (projectLink n 1 (q.1,0))-4)) :=by
    exact mul_nonneg (div_nonneg (by norm_num) (uniformConditionalRate_pos (by norm_num)).le) (Real.exp_nonneg _)
  calc
    _≤(2/uniformConditionalRate 4)*
        Real.exp (-conditionalInverseRate*(dist (projectLink n 1 (p.1,0)) (projectLink n 1 (q.1,0))-4))*
        (∑i,‖curvatureSource n (fun μ=>(b 1 μ:ℂ)) p i‖)*(∑i,‖curvatureSource n (fun μ=>(b 1 μ:ℂ)) q i‖) :=
      generatedConditional_source_decay n j b hb _ _ _ (curvatureSource_separation n _ p q)
    _≤(2/uniformConditionalRate 4)*
        Real.exp (-conditionalInverseRate*(dist (projectLink n 1 (p.1,0)) (projectLink n 1 (q.1,0))-4))*4*4 := by
      gcongr
      · exact hn p
      · exact hn q
    _=_:=by ring


/-! ## Real neutral conditional precision -/

lemma extendL_realEmbed (n : ℕ) (a : RootIndex n → ℝ) (e : Link 4 (doubleIndex n)) :
    extendL n (realEmbed a) e=(SU2WilsonAveragedCartanJets.extendFree (W:=ℝ) n a e:ℂ) :=
  extendFree_map n (fun x : ℝ=>(x:ℂ)) (by rfl) a e

lemma extendMatrix_real (n : ℕ) : ∀e i,(extendMatrix n e i).im=0 := by
  intro e i
  change (extendL n (Pi.single i 1) e).im=0
  rw [←realEmbed_single i,extendL_realEmbed]
  rfl

lemma curlMatrix_one_real (n : ℕ) : ∀p e,(curlMatrix n (fun _=>1) p e).im=0 := by
  intro p e
  have he (l : Link 4 n) : ((Pi.single e (1:ℂ) : Link 4 n → ℂ) l).im=0 :=by
    by_cases h : l=e <;> simp [h]
  simp only [curlMatrix,LinearMap.toMatrix'_apply,curlL_apply,curlAt,one_mul,
    Complex.add_im,Complex.sub_im,he,zero_add,sub_zero]

lemma rootBlockMatrix_one_real (n : ℕ) : ∀l i,(rootBlockMatrix n (fun _=>1) l i).im=0 := by
  intro l i
  change (blockL (fun _=>1) (extendL n (Pi.single i 1)) l).im=0
  rw [←realEmbed_single i]
  have he (e : Link 4 (doubleIndex n)) : (extendL n (realEmbed (Pi.single i 1)) e).im=0 :=by
    rw [extendL_realEmbed];rfl
  rw [blockL_apply]
  have hc : (1/16:ℂ).im=0:=by norm_num
  simp only [MaxwellAveragedBackground.block,cellPhase,one_pow,Finset.prod_const_one,one_mul,
    Complex.mul_im,Complex.im_sum,Complex.add_im,he,hc,mul_zero,zero_mul,zero_add,sum_const_zero]

lemma maxwellPrecision_one_real (n : ℕ) : ∀e f,(maxwellPrecision n (fun _=>1) e f).im=0 :=
  real_entries_mul _ _ (real_entries_conjTranspose _ (curlMatrix_one_real n)) (curlMatrix_one_real n)

lemma conditionalPrecision_one_real (n : ℕ) (α : ℝ)
    (A : Matrix (Link 4 (doubleIndex n)) (Link 4 (doubleIndex n)) ℂ)
    (hA : ∀e f,(A e f).im=0) : ∀i k,(conditionalPrecision n α (fun _=>1) A i k).im=0 := by
  have h1:=real_entries_mul _ _ (real_entries_mul _ _
    (real_entries_conjTranspose _ (extendMatrix_real n)) hA) (extendMatrix_real n)
  have h2:=real_entries_mul _ _ (real_entries_conjTranspose _ (rootBlockMatrix_one_real n)) (rootBlockMatrix_one_real n)
  intro i k
  simp only [conditionalPrecision,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Complex.add_im,
    Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,h1,h2,mul_zero,zero_mul,add_zero]

lemma eliminatedPrecision_one_real (n : ℕ) (α : ℝ)
    (A : Matrix (Link 4 (doubleIndex n)) (Link 4 (doubleIndex n)) ℂ)
    (hA : ∀e f,(A e f).im=0) : ∀i k,(eliminatedPrecision n α (fun _=>1) A i k).im=0 := by
  have h1:=real_entries_mul _ _ (real_entries_mul _ _ (rootBlockMatrix_one_real n)
    (real_entries_inv _ (conditionalPrecision_one_real n α A hA)))
    (real_entries_conjTranspose _ (rootBlockMatrix_one_real n))
  intro i k
  simp only [eliminatedPrecision,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,←Complex.ofReal_pow,
    Complex.sub_im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,h1,mul_zero,zero_mul,zero_add]
  simp [Matrix.one_apply,apply_ite]

lemma generatedPrecision_one_real (n : ℕ) (α : ℝ) :
    ∀j (A : Matrix (Link 4 (scaleIndex n (j+1))) (Link 4 (scaleIndex n (j+1))) ℂ),
      (∀e f,(A e f).im=0) → ∀e f,(generatedPrecision n α (fun _ _=>1) j A e f).im=0 := by
  intro j
  induction j with
  | zero=>
    intro A hA
    simpa only [generatedPrecision,one_pow] using eliminatedPrecision_one_real n α A hA
  | succ j ih=>
    intro A hA
    simp only [generatedPrecision,one_pow]
    exact ih _ (eliminatedPrecision_one_real _ α A hA)

theorem generatedConditional_identity_real (n j : ℕ) :
    ∀i k,(generatedConditional n j 4 (fun _ _=>1) i k).im=0 := by
  simp only [generatedConditional,Circle.coe_one,one_pow]
  exact conditionalPrecision_one_real n 4 _
    (generatedPrecision_one_real _ 4 _ _ (maxwellPrecision_one_real _))


/-! ## Normalized neutral and three-component curvature references

The neutral component is one real identity-background Gaussian. The charged
component is one complex Cartan-background Gaussian. Their product is the
centered quadratic reference on the current free coordinates, with the
three Wilson tangent components and their different square-covariance
factors retained. It is not the nonlinear conditional Haar law. The marks
below use the next-finer ordered curvature rows; transport of original
finest observables is a separate assertion.
-/

/-- Exact normalized marginal transport at every finite earlier elimination depth. -/
theorem historyGaussian_eliminate (n j : ℕ) (α : ℝ) (u : ℕ → Fin 4 → ℂ)
    (A : Matrix (Link 4 (scaleIndex n (j+2))) (Link 4 (scaleIndex n (j+2))) ℂ)
    (hA : (historyPrecision n (j+1) α u A).PosDef) {β : ℝ} (hβ : 0<β) :
    MeasurePreserving (fun z : NoiseIndex n (j+1) → ℂ=>z ∘ Sum.inl)
      (law (β • historyPrecision n (j+1) α u A))
      (law (β • historyPrecision n j α u
        (eliminatedPrecision (scaleIndex n (j+1)) α (fun μ=>(u (j+2) μ)^2) A))) := by
  have hM : (Matrix.fromBlocks (oldPrecision n j α u) (crossCoupling n j α u)
      (crossCoupling n j α u).conjTranspose
      (conditionalPrecision (scaleIndex n (j+1)) α (fun μ=>(u (j+2) μ)^2) A)).PosDef :=
    historyPrecision_succ_blocks n j α u A ▸ hA
  have hm:=measurePreserving_schur_marginal_scaled (oldPrecision n j α u) (crossCoupling n j α u)
    (conditionalPrecision (scaleIndex n (j+1)) α (fun μ=>(u (j+2) μ)^2) A)
    hM (conditionalPrecision_posDef n j α u A hA) hβ
  rw [←historyPrecision_succ_blocks,historyPrecision_schur_eq_generated] at hm
  exact hm

/-- The normalized actual charged history marginal uses its generated Schur interaction. -/
theorem chargedHistoryGaussian_eliminate (n j : ℕ) {α β : ℝ} (hα : 0<α) (hβ : 0<β)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ) :
    MeasurePreserving (fun z : NoiseIndex n (j+1) → ℂ=>z ∘ Sum.inl)
      (law (β • gramMatrix n (j+1) α (fun k μ=>(b k μ:ℂ))))
      (law (β • historyPrecision n j α (fun k μ=>(b k μ:ℂ))
        (eliminatedPrecision (scaleIndex n (j+1)) α (fun μ=>(b (j+2) μ:ℂ)^2)
          (maxwellPrecision (scaleIndex n (j+2)) (fun μ=>(b (j+2) μ:ℂ)^2))))) := by
  rw [gramMatrix_eq_historyPrecision hα.le]
  apply historyGaussian_eliminate n j α (fun k μ=>(b k μ:ℂ)) _ _ hβ
  rw [←gramMatrix_eq_historyPrecision hα.le]
  exact gramMatrix_posDef hα n (j+1) b hb

/-- The neutral component uses one real coordinate and the identity precision. -/
def conditionalNeutralGaussianLaw (n j : ℕ) (β : ℝ) : Measure (RootIndex n → ℝ):=
  realLaw (β • generatedConditional n j 4 (fun _ _=>1))

lemma conditionalNeutralGaussian_isProbability (n j : ℕ) {β : ℝ} (hβ : 0<β) :
    IsProbabilityMeasure (conditionalNeutralGaussianLaw n j β) :=
  isProbability_realLaw _ ((generatedConditional_posDef (by norm_num) n j (fun _ _=>1) (by intros;simp)).smul hβ)
    (real_entries_real_smul _ (generatedConditional_identity_real n j) β)

lemma curvatureSource_one_real (n : ℕ) (p : Plaquette 4 (doubleIndex n)) (i : RootIndex n) :
    (curvatureSource n (fun _=>1) p i).im=0 := by
  have he (e : Link 4 (doubleIndex n)) : (extendL n (Pi.single i 1) e).im=0 :=by
    rw [←realEmbed_single i,extendL_realEmbed]
    rfl
  rw [curvatureSource_apply,curlL_apply]
  simp only [curlAt,one_pow,one_mul,Complex.star_def,Complex.conj_im,
    Complex.add_im,Complex.sub_im,he,zero_add,sub_zero,neg_zero]

lemma curvatureSource_one_realEmbed (n : ℕ) (p : Plaquette 4 (doubleIndex n)) :
    realEmbed (fun i=>(curvatureSource n (fun _=>1) p i).re)=curvatureSource n (fun _=>1) p := by
  funext i
  apply Complex.ext <;> simp only [realEmbed,Complex.ofReal_re,Complex.ofReal_im,curvatureSource_one_real]

lemma neutral_curvature_eq_source (n : ℕ) (p : Plaquette 4 (doubleIndex n)) (a : RootIndex n → ℝ) :
    (curlL (fun _=>1) (extendL n (realEmbed a)) p).re=
      (fun i=>(curvatureSource n (fun _=>1) p i).re) ⬝ᵥ a := by
  have he:=congrArg Complex.re (complexSource_curvatureSource n (fun _=>1) p (realEmbed a))
  simp only [one_pow] at he
  rw [←he]
  simp only [complexSource,realEmbed,dotProduct,Complex.re_sum,Pi.star_apply,Complex.star_def,
    Complex.mul_re,Complex.conj_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

theorem conditionalNeutralGaussian_curvature_covariance (n j : ℕ) {β : ℝ} (hβ : 0<β)
    (p q : Plaquette 4 (doubleIndex n)) :
    covariance (fun a=>(curlL (fun _=>1) (extendL n (realEmbed a)) p).re)
      (fun a=>(curlL (fun _=>1) (extendL n (realEmbed a)) q).re) (conditionalNeutralGaussianLaw n j β)=
      (star (curvatureSource n (fun _=>1) p) ⬝ᵥ
        ((generatedConditional n j 4 (fun _ _=>1))⁻¹ *ᵥ curvatureSource n (fun _=>1) q)).re/β := by
  simp_rw [neutral_curvature_eq_source]
  change covariance _ _ (realLaw (β • generatedConditional n j 4 (fun _ _=>1)))=_
  rw [covariance_realSource_scaled _ (generatedConditional_posDef (by norm_num) n j (fun _ _=>1) (by intros;simp))
    (generatedConditional_identity_real n j) hβ,curvatureSource_one_realEmbed,curvatureSource_one_realEmbed]


theorem conditionalNeutralGaussian_curvature_decay (n j : ℕ) {β : ℝ} (hβ : 0<β)
    (p q : Plaquette 4 (doubleIndex n)) :
    ‖covariance (fun a=>(curlL (fun _=>1) (extendL n (realEmbed a)) p).re)
      (fun a=>(curlL (fun _=>1) (extendL n (realEmbed a)) q).re) (conditionalNeutralGaussianLaw n j β)‖≤
      (32/(β*uniformConditionalRate 4))*
        Real.exp (-conditionalInverseRate*(dist (projectLink n 1 (p.1,0))
          (projectLink n 1 (q.1,0))-4)) := by
  have hcov : covariance (fun a=>(curlL (fun _=>1) (extendL n (realEmbed a)) p).re)
      (fun a=>(curlL (fun _=>1) (extendL n (realEmbed a)) q).re) (conditionalNeutralGaussianLaw n j β)=
      covariance (source (curvatureSource n (fun _=>1) p)) (source (curvatureSource n (fun _=>1) q))
        (conditionalGaussianLaw n j β (fun _ _=>1)) :=by
    rw [conditionalNeutralGaussian_curvature_covariance n j hβ,
      conditionalGaussian_covariance_source n j hβ (fun _ _=>1) (by intros;simp)]
  rw [hcov]
  have h:=conditionalGaussian_source_decay n j hβ (fun _ _=>1) (by intros;simp)
    (curvatureSource n (fun _=>1) p) (curvatureSource n (fun _=>1) q) _ (curvatureSource_separation n (fun _=>1) p q)
  have hn:=curvatureSource_norm_sum_le n (fun _=>1) (by intro μ;norm_num)
  calc
    _≤(2/(β*uniformConditionalRate 4))*
        Real.exp (-conditionalInverseRate*(dist (projectLink n 1 (p.1,0))
          (projectLink n 1 (q.1,0))-4))*
        (∑i,‖curvatureSource n (fun _=>1) p i‖)*(∑i,‖curvatureSource n (fun _=>1) q i‖) :=h
    _≤(2/(β*uniformConditionalRate 4))*
        Real.exp (-conditionalInverseRate*(dist (projectLink n 1 (p.1,0))
          (projectLink n 1 (q.1,0))-4))*4*4 :=by
      have hr : 0≤(2/(β*uniformConditionalRate 4))*Real.exp (-conditionalInverseRate*(dist
          (projectLink n 1 (p.1,0)) (projectLink n 1 (q.1,0))-4)) :=by
        apply mul_nonneg _ (Real.exp_nonneg _)
        exact div_nonneg (by norm_num) (mul_nonneg hβ.le (uniformConditionalRate_pos (by norm_num)).le)
      gcongr
      · exact hn p
      · exact hn q
    _=_:=by ring

/-- One neutral real component carries the same Wilson factor one half. -/
def conditionalNeutralGaussianCurvatureEnergy (n j : ℕ) (β : ℝ)
    (p : Plaquette 4 (doubleIndex n)) (a : RootIndex n → ℝ) : ℝ:=
  (β/2)*((curlL (fun _=>1) (extendL n (realEmbed a)) p).re^2-
    ∫y,(curlL (fun _=>1) (extendL n (realEmbed y)) p).re^2 ∂conditionalNeutralGaussianLaw n j β)

theorem conditionalNeutralGaussian_curvature_energy_covariance (n j : ℕ) {β : ℝ} (hβ : 0<β)
    (p q : Plaquette 4 (doubleIndex n)) :
    covariance (conditionalNeutralGaussianCurvatureEnergy n j β p) (conditionalNeutralGaussianCurvatureEnergy n j β q)
      (conditionalNeutralGaussianLaw n j β)=
      (1/2:ℝ)*((star (curvatureSource n (fun _=>1) p) ⬝ᵥ
        ((generatedConditional n j 4 (fun _ _=>1))⁻¹ *ᵥ curvatureSource n (fun _=>1) q)).re)^2 := by
  unfold conditionalNeutralGaussianCurvatureEnergy conditionalNeutralGaussianLaw
  simp_rw [neutral_curvature_eq_source]
  rw [covariance_centered_realSource_energy _
    (generatedConditional_posDef (by norm_num) n j (fun _ _=>1) (by intros;simp))
    (generatedConditional_identity_real n j) hβ,curvatureSource_one_realEmbed,curvatureSource_one_realEmbed]

theorem conditionalNeutralGaussian_curvature_energy_decay (n j : ℕ) {β : ℝ} (hβ : 0<β)
    (p q : Plaquette 4 (doubleIndex n)) :
    ‖covariance (conditionalNeutralGaussianCurvatureEnergy n j β p) (conditionalNeutralGaussianCurvatureEnergy n j β q)
      (conditionalNeutralGaussianLaw n j β)‖≤
      (1/2:ℝ)*((32/uniformConditionalRate 4)*
        Real.exp (-conditionalInverseRate*(dist (projectLink n 1 (p.1,0))
          (projectLink n 1 (q.1,0))-4)))^2 := by
  rw [conditionalNeutralGaussian_curvature_energy_covariance n j hβ,Real.norm_of_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))]
  have h:=conditionalGaussian_curvature_energy_decay n j hβ (fun _ _=>1) (by intros;simp) p q
  rw [conditionalGaussian_curvature_energy_covariance n j hβ (fun _ _=>1) (by intros;simp),Real.norm_of_nonneg (sq_nonneg _)] at h
  simp only [Circle.coe_one] at h
  have hr:=Complex.abs_re_le_norm (star (curvatureSource n (fun _=>1) p) ⬝ᵥ
    ((generatedConditional n j 4 (fun _ _=>1))⁻¹ *ᵥ curvatureSource n (fun _=>1) q))
  have hs:=(pow_le_pow_left₀ (abs_nonneg _) hr 2)
  rw [sq_abs] at hs
  exact mul_le_mul_of_nonneg_left (hs.trans h) (by norm_num)


/-- One neutral real coordinate and one charged complex coordinate per free link. -/
def conditionalColorGaussianLaw (n j : ℕ) (β : ℝ) (b : ℕ → Fin 4 → Circle) :
    Measure ((RootIndex n → ℝ) × (RootIndex n → ℂ)):=
  (conditionalNeutralGaussianLaw n j β).prod (conditionalGaussianLaw n j β b)

def conditionalColorGaussianCurvatureEnergy (n j : ℕ) (β : ℝ) (b : ℕ → Fin 4 → Circle)
    (p : Plaquette 4 (doubleIndex n)) (az : (RootIndex n → ℝ) × (RootIndex n → ℂ)) : ℝ:=
  conditionalNeutralGaussianCurvatureEnergy n j β p az.1+conditionalGaussianCurvatureEnergy n j β b p az.2

lemma conditionalNeutralGaussianCurvatureEnergy_memLp (n j : ℕ) {β : ℝ} (hβ : 0<β)
    (p : Plaquette 4 (doubleIndex n)) :
    MemLp (conditionalNeutralGaussianCurvatureEnergy n j β p) 2 (conditionalNeutralGaussianLaw n j β) := by
  unfold conditionalNeutralGaussianCurvatureEnergy
  simp_rw [neutral_curvature_eq_source]
  change MemLp _ 2 (realLaw (β • generatedConditional n j 4 (fun _ _=>1)))
  let :=isProbability_realLaw (β • generatedConditional n j 4 (fun _ _=>1))
    ((generatedConditional_posDef (by norm_num) n j (fun _ _=>1) (by intros;simp)).smul hβ)
    (real_entries_real_smul _ (generatedConditional_identity_real n j) β)
  have hp:=realSource_sq_memLp (β • generatedConditional n j 4 (fun _ _=>1))
    ((generatedConditional_posDef (by norm_num) n j (fun _ _=>1) (by intros;simp)).smul hβ)
    (real_entries_real_smul _ (generatedConditional_identity_real n j) β)
    (fun i=>(curvatureSource n (fun _=>1) p i).re)
  simpa only [Pi.sub_def] using (hp.sub (memLp_const _)).const_mul (β/2)

lemma conditionalGaussianCurvatureEnergy_memLp (n j : ℕ) {β : ℝ} (hβ : 0<β)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ) (p : Plaquette 4 (doubleIndex n)) :
    MemLp (conditionalGaussianCurvatureEnergy n j β b p) 2 (conditionalGaussianLaw n j β b) := by
  unfold conditionalGaussianCurvatureEnergy
  simp_rw [←complexSource_curvatureSource n (fun μ=>(b 1 μ:ℂ)) p]
  change MemLp _ 2 (law (β • generatedConditional n j 4 b))
  let :=isProbability_law (β • generatedConditional n j 4 b)
    ((generatedConditional_posDef (by norm_num) n j b hb).smul hβ)
  have hp:=complexSource_norm_sq_memLp (β • generatedConditional n j 4 b)
    ((generatedConditional_posDef (by norm_num) n j b hb).smul hβ)
    (curvatureSource n (fun μ=>(b 1 μ:ℂ)) p)
  simpa only [Pi.sub_def] using (hp.sub (memLp_const _)).const_mul (β/2)

theorem conditionalColorGaussian_curvature_energy_covariance (n j : ℕ) {β : ℝ} (hβ : 0<β)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ) (p q : Plaquette 4 (doubleIndex n)) :
    covariance (conditionalColorGaussianCurvatureEnergy n j β b p) (conditionalColorGaussianCurvatureEnergy n j β b q)
      (conditionalColorGaussianLaw n j β b)=
      (1/2:ℝ)*((star (curvatureSource n (fun _=>1) p) ⬝ᵥ
        ((generatedConditional n j 4 (fun _ _=>1))⁻¹ *ᵥ curvatureSource n (fun _=>1) q)).re)^2+
      ‖star (curvatureSource n (fun μ=>(b 1 μ:ℂ)) p) ⬝ᵥ
        ((generatedConditional n j 4 b)⁻¹ *ᵥ curvatureSource n (fun μ=>(b 1 μ:ℂ)) q)‖^2 := by
  let μ:=conditionalNeutralGaussianLaw n j β
  let ν:=conditionalGaussianLaw n j β b
  let :=conditionalNeutralGaussian_isProbability n j hβ
  let :=conditionalGaussian_isProbability n j hβ b hb
  have hN (r : Plaquette 4 (doubleIndex n)) : MemLp (conditionalNeutralGaussianCurvatureEnergy n j β r) 2 μ:=
    conditionalNeutralGaussianCurvatureEnergy_memLp n j hβ r
  have hC (r : Plaquette 4 (doubleIndex n)) : MemLp (conditionalGaussianCurvatureEnergy n j β b r) 2 ν:=
    conditionalGaussianCurvatureEnergy_memLp n j hβ b hb r
  have hn : covariance (fun az : (RootIndex n → ℝ) × (RootIndex n → ℂ)=>conditionalNeutralGaussianCurvatureEnergy n j β p az.1)
      (fun az=>conditionalNeutralGaussianCurvatureEnergy n j β q az.1) (μ.prod ν)=
      covariance (conditionalNeutralGaussianCurvatureEnergy n j β p) (conditionalNeutralGaussianCurvatureEnergy n j β q) μ := by
    have hh:=covariance_map_fun (μ:=μ.prod ν) (Z:=Prod.fst)
      (X:=conditionalNeutralGaussianCurvatureEnergy n j β p) (Y:=conditionalNeutralGaussianCurvatureEnergy n j β q)
      (by simpa only [Measure.map_fst_prod,measure_univ,one_smul] using (hN p).aestronglyMeasurable)
      (by simpa only [Measure.map_fst_prod,measure_univ,one_smul] using (hN q).aestronglyMeasurable)
      measurable_fst.aemeasurable
    simpa only [Measure.map_fst_prod,measure_univ,one_smul] using hh.symm
  have hc : covariance (fun az : (RootIndex n → ℝ) × (RootIndex n → ℂ)=>conditionalGaussianCurvatureEnergy n j β b p az.2)
      (fun az=>conditionalGaussianCurvatureEnergy n j β b q az.2) (μ.prod ν)=
      covariance (conditionalGaussianCurvatureEnergy n j β b p) (conditionalGaussianCurvatureEnergy n j β b q) ν := by
    have hh:=covariance_map_fun (μ:=μ.prod ν) (Z:=Prod.snd)
      (X:=conditionalGaussianCurvatureEnergy n j β b p) (Y:=conditionalGaussianCurvatureEnergy n j β b q)
      (by simpa only [Measure.map_snd_prod,measure_univ,one_smul] using (hC p).aestronglyMeasurable)
      (by simpa only [Measure.map_snd_prod,measure_univ,one_smul] using (hC q).aestronglyMeasurable)
      measurable_snd.aemeasurable
    simpa only [Measure.map_snd_prod,measure_univ,one_smul] using hh.symm
  change covariance ((fun az : (RootIndex n → ℝ) × (RootIndex n → ℂ) =>conditionalNeutralGaussianCurvatureEnergy n j β p az.1)+
      (fun az : (RootIndex n → ℝ) × (RootIndex n → ℂ) =>conditionalGaussianCurvatureEnergy n j β b p az.2))
      ((fun az : (RootIndex n → ℝ) × (RootIndex n → ℂ) =>conditionalNeutralGaussianCurvatureEnergy n j β q az.1)+
      (fun az : (RootIndex n → ℝ) × (RootIndex n → ℂ) =>conditionalGaussianCurvatureEnergy n j β b q az.2)) (μ.prod ν)=_
  rw [covariance_add_left ((hN p).comp_fst ν) ((hC p).comp_snd μ) (((hN q).comp_fst ν).add ((hC q).comp_snd μ)),
    covariance_add_right ((hN p).comp_fst ν) ((hN q).comp_fst ν) ((hC q).comp_snd μ),
    covariance_add_right ((hC p).comp_snd μ) ((hN q).comp_fst ν) ((hC q).comp_snd μ),
    hn,hc,covariance_fst_snd_prod (hN p) (hC q),
    covariance_comm (μ:=μ.prod ν)
      (fun az : (RootIndex n → ℝ) × (RootIndex n → ℂ)=>conditionalGaussianCurvatureEnergy n j β b p az.2)
      (fun az : (RootIndex n → ℝ) × (RootIndex n → ℂ)=>conditionalNeutralGaussianCurvatureEnergy n j β q az.1),
    covariance_fst_snd_prod (hN q) (hC p),conditionalNeutralGaussian_curvature_energy_covariance n j hβ,
    conditionalGaussian_curvature_energy_covariance n j hβ b hb]
  ring

/-- Correct three-component quadratic reference bound, uniform in volume and depth.
The distance shift includes coincident and nearby plaquettes. -/
theorem conditionalColorGaussian_curvature_energy_decay (n j : ℕ) {β : ℝ} (hβ : 0<β)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ)
    (p q : Plaquette 4 (doubleIndex n)) :
    ‖covariance (conditionalColorGaussianCurvatureEnergy n j β b p) (conditionalColorGaussianCurvatureEnergy n j β b q)
      (conditionalColorGaussianLaw n j β b)‖≤
      (3/2:ℝ)*((32/uniformConditionalRate 4)*
        Real.exp (-conditionalInverseRate*(dist (projectLink n 1 (p.1,0))
          (projectLink n 1 (q.1,0))-4)))^2 := by
  have he : covariance (conditionalColorGaussianCurvatureEnergy n j β b p) (conditionalColorGaussianCurvatureEnergy n j β b q)
      (conditionalColorGaussianLaw n j β b)=
      covariance (conditionalNeutralGaussianCurvatureEnergy n j β p) (conditionalNeutralGaussianCurvatureEnergy n j β q)
        (conditionalNeutralGaussianLaw n j β)+
      covariance (conditionalGaussianCurvatureEnergy n j β b p) (conditionalGaussianCurvatureEnergy n j β b q)
        (conditionalGaussianLaw n j β b) := by
    rw [conditionalColorGaussian_curvature_energy_covariance n j hβ b hb,
      conditionalNeutralGaussian_curvature_energy_covariance n j hβ,
      conditionalGaussian_curvature_energy_covariance n j hβ b hb]
  rw [he]
  calc
    _≤‖covariance (conditionalNeutralGaussianCurvatureEnergy n j β p) (conditionalNeutralGaussianCurvatureEnergy n j β q)
        (conditionalNeutralGaussianLaw n j β)‖+
      ‖covariance (conditionalGaussianCurvatureEnergy n j β b p) (conditionalGaussianCurvatureEnergy n j β b q)
        (conditionalGaussianLaw n j β b)‖ :=norm_add_le _ _
    _≤(1/2:ℝ)*((32/uniformConditionalRate 4)*
        Real.exp (-conditionalInverseRate*(dist (projectLink n 1 (p.1,0))
          (projectLink n 1 (q.1,0))-4)))^2+
      ((32/uniformConditionalRate 4)*
        Real.exp (-conditionalInverseRate*(dist (projectLink n 1 (p.1,0))
          (projectLink n 1 (q.1,0))-4)))^2 :=
      add_le_add (conditionalNeutralGaussian_curvature_energy_decay n j hβ p q)
        (conditionalGaussian_curvature_energy_decay n j hβ b hb p q)
    _=_:=by ring


#print axioms historyGaussian_eliminate
#print axioms chargedHistoryGaussian_eliminate
#print axioms conditionalNeutralGaussian_curvature_energy_decay
#print axioms conditionalColorGaussian_curvature_energy_covariance
#print axioms conditionalColorGaussian_curvature_energy_decay
#print axioms generatedConditional_identity_real

#print axioms conditionalGaussian_curvature_energy_covariance
#print axioms conditionalGaussian_curvature_energy_decay
#print axioms conditionalGaussian_source_decay
#print axioms conditionalGaussian_complexSource_decay
#print axioms conditionalGaussian_square_decay
#print axioms conditionalGaussian_shift_square_decay
#print axioms conditionalGaussian_curvature_decay

#print axioms generatedConditional_inverse_exp_decay
#print axioms generatedConditional_identity_inverse_exp_decay
#print axioms generatedConditional_inverse_weighted_row
#print axioms generatedConditional_identity_inverse_weighted_row
#print axioms generatedConditional_upper
#print axioms generatedConditional_source_decay
#print axioms generatedConditional_identity_source_decay
end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedConditionalLocality
