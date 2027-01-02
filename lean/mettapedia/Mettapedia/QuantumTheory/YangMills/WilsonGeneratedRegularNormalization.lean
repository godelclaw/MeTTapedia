import Mettapedia.QuantumTheory.YangMills.WilsonGeneratedNormalizerMoments
import Mettapedia.QuantumTheory.YangMills.WilsonReferenceBoundaryLocality
import Mettapedia.ProbabilityTheory.BoundedTiltComparison
import Mettapedia.Analysis.PolynomialCutoff

/-!
# Regular-kernel normalization under the first generated Wilson law

The first generated Wilson prior and its Haar normalizer remain exact.
A shifted physical-source expansion bounds finite products of regular
normalized-kernel remainders without independence or global chart conditioning.
All marked statements retain the complete integer-winding kinetic source.

Let H be the existing source entropy and C_R the existing `remainderPrice`.
The explicit prices are C_exp=2^20*exp(1)*C_R and C_norm=C_exp+C_R.
For beta>=1, first width s>=4 beta and next width 0<=u<=8 beta,
local insertions dominated by the actual remainder and bounded by one have
source-marked exponential cost exp(H*card(T)+C_exp*card(L)/beta).

The physical cutoff is the frozen C4 polynomial applied to
(8*plaquettePotential-theta^2)/(3*theta^2). The row cutoff is its product
over the actual at-most-256-plaquette path neighborhood. It is one at
plaquette chords <=theta/2 and zero at a witness >=theta. Multiplying the
actual kernel remainder by this cutoff preserves gauge invariance and gives
a unit bound at theta=p/sqrt(beta) whenever 3*2^39*p^4<=beta.
The signed regular insertion has log normalizer bounded in absolute value
by C_norm*card(L)/beta. Its explicitly normalized tilted law retains the
physical source with extra entropy C_norm*card(L)/beta.

For the existing logarithmic collar of selected kernel rows this price is
C_norm*bufferVolumeCoefficient*(1+log(beta))^4/beta per seed row. It can be
absorbed in any fixed positive fraction of p^2 at the frozen schedule
p=p0*(1+log(beta))^2 above a threshold chosen before torus volume and seed
sets. A nonzero actual torus remainder survives the cutoff.

The complement is retained by an exact density factorization. These bounds
concern a regular insertion into the full FIRST generated prior; the tilted
law is not silently identified with the complete next generated density.
No fixed-retained current posterior, uncut complement exponential, completed-
reference ratio, derivative activity norm, signed reserve or arbitrary-history
closure is inferred. The geometric seed set consists of kernel rows; its
identification with physical bad-cell supports remains separate.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Finset MeasureTheory
open scoped Classical Quaternion Topology
namespace Mettapedia.QuantumTheory.YangMills.WilsonGeneratedRegularNormalization
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonBlockPilot SU2WilsonCoordinates
open SU2WilsonAveragedBlock SU2WilsonAveragedClassical SU2WilsonAveragedKernel
open SU2WilsonAveragedFiniteEnergy SU2WilsonAveragedNormalizerExtraction SU2WilsonAveragedPaths
open WilsonFiniteKernelExtraction WilsonGeneratedNormalizerMoments WilsonBlockElimination
open WilsonKineticReference WilsonKineticResponse WilsonKineticWinding

attribute [local irreducible] sourceRate

def localRate : ℝ := curvatureRate/1024
lemma localRate_pos : 0<localRate:=div_pos curvatureRate_pos (by norm_num)
def localEntropy : ℝ :=256*WilsonGeneratedSourceEntry.entropy
lemma localEntropy_pos : 0<localEntropy:=mul_pos (by norm_num) WilsonGeneratedSourceEntry.entropy_pos

@[fun_prop] lemma continuous_neighborhoodAction {n : ℕ} (l : Link 4 n) :
    Continuous (fun U : Field (doubleIndex n)=>neighborhoodAction U l) :=by
  unfold neighborhoodAction SU2WilsonBlockIntegration.potential holonomy
  fun_prop

theorem joint_local_source (n j : ℕ) {β s : ℝ} (hβ : 0<β) (hs : 4*β≤s)
    (S : Finset (Link 4 n)) (T : Finset (Plaquette 4 (doubleIndex n))) :
    (∫U,Real.exp (sourceRate*β*integerEnergy j T U)*
      (∏l∈S,Real.exp (localRate*β*neighborhoodAction U l-localEntropy))
      ∂fineLaw n (WilsonGeneratedSourceEntry.density n β s))≤
      Real.exp (WilsonGeneratedSourceEntry.entropy*(T.card:ℝ)) :=by
  let μ:=fineLaw n (WilsonGeneratedSourceEntry.density n β s)
  let : IsProbabilityMeasure μ:=isProbabilityMeasure_normalizedLaw volume _
    (WilsonGeneratedSourceEntry.density_pos n β s)
  let N:=S.biUnion meanCurvatureNeighborhood
  have hb (U : Field (doubleIndex n)) :
      localRate*(∑l∈S,neighborhoodAction U l)≤sourceRate*integerEnergy j N U :=by
    have h:=Mettapedia.ProbabilityTheory.FiniteWitnesses.sum_neighborhoods_le_incidence
      meanCurvatureNeighborhood
      (fun p : Plaquette 4 (doubleIndex n)=>SU2WilsonBlockIntegration.potential (holonomy (fun i=>U (linkAt p i))))
      (fun _=>(SU2WilsonBlockIntegration.potential_bounds _).1) meanCurvatureNeighborhood_incidence_le S
    have he : wilsonReserve*(∑p∈N,SU2WilsonBlockIntegration.potential (holonomy (fun i=>U (linkAt p i))))≤ integerEnergy j N U:=by
      rw [mul_sum]
      exact sum_le_sum (fun p _=>integerEnergyTerm_lower j U p)
    calc
      _≤localRate*(1024*∑p∈N,SU2WilsonBlockIntegration.potential (holonomy (fun i=>U (linkAt p i)))):=
        mul_le_mul_of_nonneg_left h localRate_pos.le
      _=sourceRate*(wilsonReserve*∑p∈N,SU2WilsonBlockIntegration.potential (holonomy (fun i=>U (linkAt p i)))):=by
        unfold localRate curvatureRate;ring
      _≤_:=mul_le_mul_of_nonneg_left he sourceRate_pos.le
  have hpoint (U : Field (doubleIndex n)) :
      Real.exp (sourceRate*β*integerEnergy j T U)*(∏l∈S,Real.exp (localRate*β*neighborhoodAction U l-localEntropy))≤
        Real.exp (-localEntropy*(S.card:ℝ))*Real.exp ((2*sourceRate)*β*integerEnergy j (N∪T) U) :=by
    rw [←Real.exp_sum,←Real.exp_add,←Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,←Finset.mul_sum]
    have hn : integerEnergy j N U≤ integerEnergy j (N∪T) U:=
      integerEnergy_mono j subset_union_left U
    have ht : integerEnergy j T U≤ integerEnergy j (N∪T) U:=
      integerEnergy_mono j subset_union_right U
    have hh:=mul_le_mul_of_nonneg_left (hb U) hβ.le
    have hn':=mul_le_mul_of_nonneg_left hn (mul_pos sourceRate_pos hβ).le
    have ht':=mul_le_mul_of_nonneg_left ht (mul_pos sourceRate_pos hβ).le
    nlinarith only [hh,hn',ht']
  have hi:=integral_mono
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun μ (by fun_prop))
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun μ (by fun_prop)) hpoint
  rw [integral_const_mul] at hi
  have hh:=WilsonGeneratedSourceEntry.integer_source n j hβ hs (N∪T)
  have hcard : ((N∪T).card:ℝ)≤256*(S.card:ℝ)+(T.card:ℝ):=by
    have hn : (N.card:ℝ)≤256*(S.card:ℝ):=by exact_mod_cast card_meanCurvatureUnion_le S
    have hu : ((N∪T).card:ℝ)≤(N.card:ℝ)+(T.card:ℝ):=by exact_mod_cast card_union_le N T
    linarith only [hn,hu]
  have he:=Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hcard WilsonGeneratedSourceEntry.entropy_pos.le)
  apply hi.trans
  have hm:=mul_le_mul_of_nonneg_left (hh.trans he) (Real.exp_pos (-localEntropy*(S.card:ℝ))).le
  exact hm.trans_eq (by rw [←Real.exp_add];congr 1;unfold localEntropy;ring)

def remainderSize : ℝ :=1536*65536
lemma remainderSize_pos : 0<remainderSize:=by norm_num [remainderSize]
def exponentialPrice : ℝ :=
  Real.exp 1*remainderSize/localRate^2*(4*localEntropy^2+8)
lemma exponentialPrice_eq : exponentialPrice=(1048576:ℝ)*Real.exp 1*remainderPrice :=by
  unfold exponentialPrice remainderPrice localRate localEntropy remainderSize
  field_simp [curvatureRate_pos.ne']
  ring

lemma exponentialPrice_pos : 0<exponentialPrice:=by
  unfold exponentialPrice
  positivity [remainderSize_pos,localRate_pos]

lemma remainder_thermal_bound {β u : ℝ} (hβ : 1≤β) (hu : 0≤u) (huβ : u≤8*β)
    {n : ℕ} (U : Field (doubleIndex n)) (l : Link 4 n) :
    |remainder u (mean U l)|≤remainderSize*β*(neighborhoodAction U l)^2 :=by
  have hh : 64*u+1024≤1536*β:=by linarith only [hβ,huβ]
  have h:=remainder_local hu U l
  have hc:=mul_le_mul_of_nonneg_right hh
    (by positivity : (0:ℝ)≤65536*(neighborhoodAction U l)^2)
  unfold remainderSize
  nlinarith only [h,hc]

lemma insertion_exp_envelope {β u : ℝ} (hβ : 1≤β) (hu : 0≤u) (huβ : u≤8*β)
    {n : ℕ} (U : Field (doubleIndex n)) (l : Link 4 n) (F : ℝ)
    (hF1 : |F|≤1) (hFR : |F|≤|remainder u (mean U l)|) :
    Real.exp F≤
      (1+4*(Real.exp 1*remainderSize/(localRate^2*β))*localEntropy^2)+
        (8*(Real.exp 1*remainderSize/(localRate^2*β)))*
          Real.exp (localRate*β*neighborhoodAction U l-localEntropy) :=by
  have hβ0 : 0<β:=by linarith only [hβ]
  have he:=Mettapedia.ProbabilityTheory.FiniteWitnesses.abs_exp_sub_one_le_abs_mul_exp_abs F
  have hexp:=Real.exp_le_exp.mpr hF1
  have hf:=mul_le_mul_of_nonneg_left hexp (abs_nonneg F)
  have hr:=mul_le_mul_of_nonneg_right (hFR.trans (remainder_thermal_bound hβ hu huβ U l)) (Real.exp_pos 1).le
  have hp:=Mettapedia.ProbabilityTheory.FiniteExponentialSources.power_le_shifted_exp
    (show 0≤localRate*β*neighborhoodAction U l by positivity [localRate_pos,neighborhoodAction_nonneg U l])
    localEntropy_pos.le 2
  norm_num only [Nat.factorial_succ,Nat.factorial_zero,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] at hp
  have hk : 0≤Real.exp 1*remainderSize/(localRate^2*β):=by positivity [remainderSize_pos,localRate_pos]
  have hm:=mul_le_mul_of_nonneg_left hp hk
  have hcancel : (Real.exp 1*remainderSize/(localRate^2*β))*(localRate*β*neighborhoodAction U l)^2=
      Real.exp 1*remainderSize*β*(neighborhoodAction U l)^2:=by
    field_simp [localRate_pos.ne',hβ0.ne']
  rw [hcancel] at hm
  have hle:=le_abs_self (Real.exp F-1)
  nlinarith only [he,hf,hr,hm,hle]

theorem source_exp_sum {β s u : ℝ} (hβ : 1≤β) (hs : 4*β≤s)
    (hu : 0≤u) (huβ : u≤8*β) (n j : ℕ)
    (L : Finset (Link 4 n)) (T : Finset (Plaquette 4 (doubleIndex n)))
    (F : Link 4 n→C(Field (doubleIndex n),ℝ))
    (hF1 : ∀l∈L,∀U,|F l U|≤1)
    (hFR : ∀l∈L,∀U,|F l U|≤|remainder u (mean U l)|) :
    (∫U,Real.exp (sourceRate*β*integerEnergy j T U)*Real.exp (∑l∈L,F l U)
      ∂fineLaw n (WilsonGeneratedSourceEntry.density n β s))≤
      Real.exp (WilsonGeneratedSourceEntry.entropy*(T.card:ℝ)+
        (exponentialPrice/β)*(L.card:ℝ)) :=by
  have hβ0 : 0<β:=by linarith only [hβ]
  let μ:=fineLaw n (WilsonGeneratedSourceEntry.density n β s)
  let : IsProbabilityMeasure μ:=isProbabilityMeasure_normalizedLaw volume _
    (WilsonGeneratedSourceEntry.density_pos n β s)
  let G:=fun U : Field (doubleIndex n)=>Real.exp (sourceRate*β*integerEnergy j T U)
  let g:=fun l : Link 4 n=>fun U : Field (doubleIndex n)=>
    Real.exp (localRate*β*neighborhoodAction U l-localEntropy)
  let k:=Real.exp 1*remainderSize/(localRate^2*β)
  have hk : 0≤k:=by dsimp [k];positivity [remainderSize_pos,localRate_pos]
  let a:=1+4*k*localEntropy^2
  let b:=8*k
  have ha : 0<a:=by dsimp [a];positivity
  have hb : 0≤b:=by dsimp [b];positivity
  have hpoint (U : Field (doubleIndex n)) :
      G U*Real.exp (∑l∈L,F l U)≤G U*(∏l∈L,(a+b*g l U)) :=by
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    rw [Real.exp_sum]
    exact prod_le_prod₀ (fun _ _=>(Real.exp_pos _).le)
      (fun l hl=>insertion_exp_envelope hβ hu huβ U l (F l U) (hF1 l hl U) (hFR l hl U))
  have hi (S : Finset (Link 4 n)) (_ : S∈L.powerset) : Integrable (fun U=>G U*(∏l∈S,g l U)) μ:=
    CompactTransferGap.IntegralKernel.integrable_continuous_fun μ (by fun_prop)
  have hbound (S : Finset (Link 4 n)) (_ : S∈L.powerset) :
      (∫U,G U*(∏l∈S,g l U) ∂μ)≤Real.exp (WilsonGeneratedSourceEntry.entropy*(T.card:ℝ)):=
    joint_local_source n j hβ0 hs S T
  have hmono:=integral_mono
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun μ (by fun_prop))
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun μ (by fun_prop)) hpoint
  have hmix:=Mettapedia.ProbabilityTheory.FiniteExponentialSources.integral_weighted_affine_product_le
    μ L g G (Real.exp (WilsonGeneratedSourceEntry.entropy*(T.card:ℝ))) ha hb hi hbound
  have hab : a+b=1+exponentialPrice/β:=by
    dsimp [a,b,k,exponentialPrice]
    field_simp
    ring
  have hsum : (a+b)^L.card≤Real.exp ((exponentialPrice/β)*(L.card:ℝ)) :=by
    rw [hab]
    have hp:=pow_le_pow_left₀ (show 0≤1+exponentialPrice/β by positivity [exponentialPrice_pos])
      (by simpa only [add_comm] using Real.add_one_le_exp (exponentialPrice/β)) L.card
    exact hp.trans_eq (by rw [←Real.exp_nat_mul];congr 1;ring)
  apply (hmono.trans hmix).trans
  exact (mul_le_mul_of_nonneg_right hsum (Real.exp_pos _).le).trans_eq (by rw [←Real.exp_add];congr 1;ring)

open Mettapedia.Analysis.PolynomialCutoff

def plaquetteGood {n : ℕ} (θ : ℝ) (p : Plaquette 4 (doubleIndex n))
    (U : Field (doubleIndex n)) : ℝ:=
  cutoff ((8*SU2WilsonBlockIntegration.potential (holonomy (fun i=>U (linkAt p i)))-θ^2)/(3*θ^2))

@[fun_prop] lemma continuous_plaquetteGood {n : ℕ} (θ : ℝ) (p : Plaquette 4 (doubleIndex n)) :
    Continuous (plaquetteGood θ p) :=by
  unfold plaquetteGood
  exact contDiff_cutoff.continuous.comp (by unfold SU2WilsonBlockIntegration.potential holonomy;fun_prop)

lemma plaquetteGood_bounds {n : ℕ} (θ : ℝ) (p : Plaquette 4 (doubleIndex n)) (U : Field (doubleIndex n)) :
    0≤plaquetteGood θ p U ∧ plaquetteGood θ p U≤1:=cutoff_bounds _

lemma plaquetteGood_one {n : ℕ} {θ : ℝ} (hθ : 0<θ)
    (p : Plaquette 4 (doubleIndex n)) (U : Field (doubleIndex n))
    (hp : SU2WilsonBlockIntegration.potential (holonomy (fun i=>U (linkAt p i)))≤θ^2/8) :
    plaquetteGood θ p U=1 :=by
  apply cutoff_of_nonpos
  exact div_nonpos_of_nonpos_of_nonneg (by linarith only [hp]) (by positivity)

lemma plaquetteGood_zero {n : ℕ} {θ : ℝ} (hθ : 0<θ)
    (p : Plaquette 4 (doubleIndex n)) (U : Field (doubleIndex n))
    (hp : θ^2/2≤SU2WilsonBlockIntegration.potential (holonomy (fun i=>U (linkAt p i)))) :
    plaquetteGood θ p U=0 :=by
  apply cutoff_of_one_le
  exact (le_div_iff₀ (by positivity : 0<3*θ^2)).mpr (by linarith only [hp])

def regularCutoff {n : ℕ} (θ : ℝ) (l : Link 4 n) (U : Field (doubleIndex n)) : ℝ:=
  ∏p∈meanCurvatureNeighborhood l,plaquetteGood θ p U

@[fun_prop] lemma continuous_regularCutoff {n : ℕ} (θ : ℝ) (l : Link 4 n) :
    Continuous (regularCutoff θ l) :=by unfold regularCutoff;fun_prop

lemma regularCutoff_bounds {n : ℕ} (θ : ℝ) (l : Link 4 n) (U : Field (doubleIndex n)) :
    0≤regularCutoff θ l U ∧ regularCutoff θ l U≤1 :=by
  exact ⟨prod_nonneg (fun p _=>(plaquetteGood_bounds θ p U).1),
    prod_le_one₀ (fun p _=>(plaquetteGood_bounds θ p U).1) (fun p _=>(plaquetteGood_bounds θ p U).2)⟩

lemma regularCutoff_one {n : ℕ} {θ : ℝ} (hθ : 0<θ) (l : Link 4 n) (U : Field (doubleIndex n))
    (hU : ∀p∈meanCurvatureNeighborhood l,
      SU2WilsonBlockIntegration.potential (holonomy (fun i=>U (linkAt p i)))≤θ^2/8) :
    regularCutoff θ l U=1 :=by
  exact prod_eq_one (fun p hp=>plaquetteGood_one hθ p U (hU p hp))

lemma regularCutoff_action {n : ℕ} {θ : ℝ} (hθ : 0<θ) (l : Link 4 n) (U : Field (doubleIndex n))
    (hχ : regularCutoff θ l U≠0) : neighborhoodAction U l≤128*θ^2 :=by
  have hp (p : Plaquette 4 (doubleIndex n)) (hp : p∈meanCurvatureNeighborhood l) :
      SU2WilsonBlockIntegration.potential (holonomy (fun i=>U (linkAt p i)))≤θ^2/2 :=by
    by_contra hh
    have hz:=plaquetteGood_zero hθ p U (by linarith only [hh])
    exact (prod_ne_zero_iff.mp hχ p hp) hz
  have hs:=sum_le_sum hp
  rw [sum_const,nsmul_eq_mul] at hs
  have hc : ((meanCurvatureNeighborhood l).card:ℝ)≤256:=by exact_mod_cast card_meanCurvatureNeighborhood_le l
  unfold neighborhoodAction
  nlinarith only [hs,mul_le_mul_of_nonneg_right hc (by positivity : (0:ℝ)≤θ^2/2)]

def regularRemainder (u θ : ℝ) (n : ℕ) (l : Link 4 n) : C(Field (doubleIndex n),ℝ):=
  ⟨fun U=>regularCutoff θ l U*remainder u (mean U l),
    (continuous_regularCutoff θ l).mul ((contDiff_remainder u 0).continuous.comp (continuous_mean l))⟩

lemma regularRemainder_bound (u θ : ℝ) (n : ℕ) (l : Link 4 n) (U : Field (doubleIndex n)) :
    |regularRemainder u θ n l U|≤|remainder u (mean U l)| :=by
  change |regularCutoff θ l U*remainder u (mean U l)|≤_
  rw [abs_mul,abs_of_nonneg (regularCutoff_bounds θ l U).1]
  exact mul_le_of_le_one_left (abs_nonneg _) (regularCutoff_bounds θ l U).2

def regularityPrice : ℝ:=16384*remainderSize
lemma regularityPrice_pos : 0<regularityPrice:=mul_pos (by norm_num) remainderSize_pos

lemma regularRemainder_unit {β u p : ℝ} (hβ : 1≤β) (hu : 0≤u) (huβ : u≤8*β) (hp : 0<p)
    (hcap : regularityPrice*p^4≤β) (n : ℕ) (l : Link 4 n) (U : Field (doubleIndex n)) :
    |regularRemainder u (p/Real.sqrt β) n l U|≤1 :=by
  have hβ0 : 0<β:=by linarith only [hβ]
  have hθ : 0<p/Real.sqrt β:=div_pos hp (Real.sqrt_pos.mpr hβ0)
  by_cases hχ : regularCutoff (p/Real.sqrt β) l U=0
  · simp [regularRemainder,hχ]
  have ha:=regularCutoff_action hθ l U hχ
  have hr:=(regularRemainder_bound u (p/Real.sqrt β) n l U).trans (remainder_thermal_bound hβ hu huβ U l)
  have hpow:=pow_le_pow_left₀ (neighborhoodAction_nonneg U l) ha 2
  have hm:=mul_le_mul_of_nonneg_left hpow (show 0≤remainderSize*β by positivity [remainderSize_pos])
  have he : remainderSize*β*(128*(p/Real.sqrt β)^2)^2=regularityPrice*p^4/β:=by
    rw [div_pow,Real.sq_sqrt hβ0.le]
    unfold regularityPrice
    field_simp [hβ0.ne']
    ring
  rw [he] at hm
  exact (hr.trans hm).trans ((div_le_one hβ0).mpr hcap)

lemma signed_regularRemainder_bound {t u θ : ℝ} (ht : |t|≤1)
    (n : ℕ) (l : Link 4 n) (U : Field (doubleIndex n)) :
    |t*regularRemainder u θ n l U|≤|remainder u (mean U l)| :=by
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans (regularRemainder_bound u θ n l U)

lemma signed_regularRemainder_unit {β u p t : ℝ} (hβ : 1≤β) (hu : 0≤u) (huβ : u≤8*β)
    (hp : 0<p) (hcap : regularityPrice*p^4≤β) (ht : |t|≤1)
    (n : ℕ) (l : Link 4 n) (U : Field (doubleIndex n)) :
    |t*regularRemainder u (p/Real.sqrt β) n l U|≤1 :=by
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans (regularRemainder_unit hβ hu huβ hp hcap n l U)

theorem source_regular_exponential {β s u p t : ℝ} (hβ : 1≤β) (hs : 4*β≤s)
    (hu : 0≤u) (huβ : u≤8*β) (hp : 0<p) (hcap : regularityPrice*p^4≤β) (ht : |t|≤1)
    (n j : ℕ) (L : Finset (Link 4 n)) (T : Finset (Plaquette 4 (doubleIndex n))) :
    (∫U,Real.exp (sourceRate*β*integerEnergy j T U)*
      Real.exp (t*(∑l∈L,regularRemainder u (p/Real.sqrt β) n l U))
      ∂fineLaw n (WilsonGeneratedSourceEntry.density n β s))≤
      Real.exp (WilsonGeneratedSourceEntry.entropy*(T.card:ℝ)+
        (exponentialPrice/β)*(L.card:ℝ)) :=by
  have h:=source_exp_sum hβ hs hu huβ n j L T
    (fun l=>t • regularRemainder u (p/Real.sqrt β) n l)
    (fun l _ U=>signed_regularRemainder_unit hβ hu huβ hp hcap ht n l U)
    (fun l _ U=>signed_regularRemainder_bound ht n l U)
  simpa only [ContinuousMap.smul_apply,smul_eq_mul,←Finset.mul_sum] using h

lemma plaquetteGood_gauge {n : ℕ} (θ : ℝ) (p : Plaquette 4 (doubleIndex n))
    (g : Site 4 (doubleIndex n)→SU2) (U : Field (doubleIndex n)) :
    plaquetteGood θ p (gaugeAct g U)=plaquetteGood θ p U :=by
  have h:=SU2WilsonAssembly.ScaleTwo.plaquetteAction_gauge p g U
  simp only [SU2WilsonAssembly.ScaleTwo.plaquetteAction_apply] at h
  unfold plaquetteGood
  rw [h]

lemma regularRemainder_gauge (u θ : ℝ) (n : ℕ) (l : Link 4 n)
    (g : Site 4 (doubleIndex n)→SU2) (U : Field (doubleIndex n)) :
    regularRemainder u θ n l (gaugeAct g U)=regularRemainder u θ n l U :=by
  simp only [regularRemainder,ContinuousMap.coe_mk,regularCutoff,plaquetteGood_gauge,WilsonFiniteKernelExtraction.remainder_gauge]

def insertion (u θ t : ℝ) (n : ℕ) (L : Finset (Link 4 n)) : C(Field (doubleIndex n),ℝ):=
  t • ∑l∈L,regularRemainder u θ n l

@[simp] lemma insertion_apply (u θ t : ℝ) (n : ℕ) (L : Finset (Link 4 n)) (U : Field (doubleIndex n)) :
    insertion u θ t n L U=t*(∑l∈L,regularRemainder u θ n l U):=by simp [insertion]

lemma insertion_bound {t u θ : ℝ} (ht : |t|≤1) (n : ℕ) (L : Finset (Link 4 n)) (U : Field (doubleIndex n)) :
    |insertion u θ t n L U|≤selectedRemainder u L U :=by
  rw [insertion_apply,abs_mul]
  calc
    _≤|∑l∈L,regularRemainder u θ n l U|:=mul_le_of_le_one_left (abs_nonneg _) ht
    _≤∑l∈L,|regularRemainder u θ n l U|:=abs_sum_le_sum_abs _ _
    _≤_:=sum_le_sum (fun l _=>regularRemainder_bound u θ n l U)

lemma mean_insertion_bound {β s u θ t : ℝ} (hβ : 1≤β) (hs : 4*β≤s)
    (hu : 0≤u) (huβ : u≤8*β) (ht : |t|≤1) (n : ℕ) (L : Finset (Link 4 n)) :
    |∫U,insertion u θ t n L U ∂fineLaw n (WilsonGeneratedSourceEntry.density n β s)|≤
      (remainderPrice/β)*(L.card:ℝ) :=by
  let μ:=fineLaw n (WilsonGeneratedSourceEntry.density n β s)
  let : IsProbabilityMeasure μ:=isProbabilityMeasure_normalizedLaw volume _
    (WilsonGeneratedSourceEntry.density_pos n β s)
  have hi:=integral_mono
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun μ (insertion u θ t n L).continuous.abs)
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun μ (continuous_selectedRemainder u L))
    (insertion_bound ht n L)
  exact (abs_integral_le_integral_abs).trans (hi.trans (mean_selected_remainder hβ hs hu huβ n L).2)

lemma log_partition_lower {β s u θ t : ℝ} (hβ : 1≤β) (hs : 4*β≤s)
    (hu : 0≤u) (huβ : u≤8*β) (ht : |t|≤1) (n : ℕ) (L : Finset (Link 4 n)) :
    -(remainderPrice/β)*(L.card:ℝ)≤
      Real.log (∫U,Real.exp (insertion u θ t n L U) ∂fineLaw n (WilsonGeneratedSourceEntry.density n β s)) :=by
  let μ:=fineLaw n (WilsonGeneratedSourceEntry.density n β s)
  let : IsProbabilityMeasure μ:=isProbabilityMeasure_normalizedLaw volume _
    (WilsonGeneratedSourceEntry.density_pos n β s)
  have hmean:=mean_insertion_bound (θ:=θ) hβ hs hu huβ ht n L
  have hj:=Mettapedia.ProbabilityTheory.ExponentialTiltEntropy.mean_le_log_integral_exp μ (insertion u θ t n L)
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun μ (insertion u θ t n L).continuous)
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun μ (Real.continuous_exp.comp (insertion u θ t n L).continuous))
  exact (by linarith only [(abs_le.mp hmean).1] : -(remainderPrice/β)*(L.card:ℝ)≤∫U,insertion u θ t n L U ∂μ).trans hj

def normalizationPrice : ℝ:=exponentialPrice+remainderPrice
lemma normalizationPrice_pos : 0<normalizationPrice:=add_pos exponentialPrice_pos remainderPrice_pos

theorem abs_log_regular_partition {β s u p t : ℝ} (hβ : 1≤β) (hs : 4*β≤s)
    (hu : 0≤u) (huβ : u≤8*β) (hp : 0<p) (hcap : regularityPrice*p^4≤β) (ht : |t|≤1)
    (n : ℕ) (L : Finset (Link 4 n)) :
    |Real.log (∫U,Real.exp (insertion u (p/Real.sqrt β) t n L U)
      ∂fineLaw n (WilsonGeneratedSourceEntry.density n β s))|≤
      (normalizationPrice/β)*(L.card:ℝ) :=by
  have hβ0 : 0<β:=by linarith only [hβ]
  let μ:=fineLaw n (WilsonGeneratedSourceEntry.density n β s)
  let : IsProbabilityMeasure μ:=isProbabilityMeasure_normalizedLaw volume _
    (WilsonGeneratedSourceEntry.density_pos n β s)
  have he:=source_regular_exponential hβ hs hu huβ hp hcap ht n 0 L ∅
  simp only [integerEnergy,sum_empty,mul_zero,Real.exp_zero,one_mul,card_empty,Nat.cast_zero,zero_add] at he
  have hpos:=MeasureTheory.integral_exp_pos
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun μ (Real.continuous_exp.comp (insertion u (p/Real.sqrt β) t n L).continuous))
  have hlog : Real.log (∫U,Real.exp (insertion u (p/Real.sqrt β) t n L U) ∂μ)≤
      (exponentialPrice/β)*(L.card:ℝ):=(Real.log_le_iff_le_exp hpos).mpr (by simpa only [insertion_apply,μ] using he)
  have hlo:=log_partition_lower (θ:=p/Real.sqrt β) hβ hs hu huβ ht n L
  have hE : 0≤(exponentialPrice/β)*(L.card:ℝ):=by positivity [exponentialPrice_pos]
  have hR : 0≤(remainderPrice/β)*(L.card:ℝ):=by positivity [remainderPrice_pos]
  unfold normalizationPrice
  rw [add_div,add_mul]
  exact abs_le.mpr ⟨by linarith only [hlo,hE],by linarith only [hlog,hR]⟩

theorem regular_source_normalized {β s u p t : ℝ} (hβ : 1≤β) (hs : 4*β≤s)
    (hu : 0≤u) (huβ : u≤8*β) (hp : 0<p) (hcap : regularityPrice*p^4≤β) (ht : |t|≤1)
    (n j : ℕ) (L : Finset (Link 4 n)) (T : Finset (Plaquette 4 (doubleIndex n))) :
    Real.log (∫U,Real.exp (sourceRate*β*integerEnergy j T U)
      ∂(fineLaw n (WilsonGeneratedSourceEntry.density n β s)).tilted
        (insertion u (p/Real.sqrt β) t n L))≤
      WilsonGeneratedSourceEntry.entropy*(T.card:ℝ)+(normalizationPrice/β)*(L.card:ℝ) :=by
  let μ:=fineLaw n (WilsonGeneratedSourceEntry.density n β s)
  let : IsProbabilityMeasure μ:=isProbabilityMeasure_normalizedLaw volume _
    (WilsonGeneratedSourceEntry.density_pos n β s)
  let f:=insertion u (p/Real.sqrt β) t n L
  let G:=fun U : Field (doubleIndex n)=>sourceRate*β*integerEnergy j T U
  have hf : Integrable (fun U=>Real.exp (f U)) μ:=
    CompactTransferGap.IntegralKernel.integrable_continuous_fun μ (Real.continuous_exp.comp f.continuous)
  have hGf : Integrable (fun U=>Real.exp (G U+f U)) μ:=
    CompactTransferGap.IntegralKernel.integrable_continuous_fun μ (by fun_prop)
  have hidentity:=Mettapedia.ProbabilityTheory.BoundedTiltComparison.log_moment_tilted μ hf hGf
  change Real.log (∫U,Real.exp (G U) ∂μ.tilted f)≤_
  rw [hidentity]
  have he:=source_regular_exponential hβ hs hu huβ hp hcap ht n j L T
  have hup : Real.log (∫U,Real.exp (G U+f U) ∂μ)≤
      WilsonGeneratedSourceEntry.entropy*(T.card:ℝ)+(exponentialPrice/β)*(L.card:ℝ) :=by
    apply (Real.log_le_iff_le_exp (MeasureTheory.integral_exp_pos hGf)).mpr
    simpa only [G,f,Real.exp_add,insertion_apply] using he
  have hlo:=log_partition_lower (θ:=p/Real.sqrt β) hβ hs hu huβ ht n L
  unfold normalizationPrice
  rw [add_div,add_mul]
  linarith only [hup,hlo]

def complementRemainder (u θ : ℝ) (n : ℕ) (l : Link 4 n) : C(Field (doubleIndex n),ℝ):=
  ⟨fun U=>(1-regularCutoff θ l U)*remainder u (mean U l),
    (continuous_const.sub (continuous_regularCutoff θ l)).mul ((contDiff_remainder u 0).continuous.comp (continuous_mean l))⟩

lemma remainder_split (u θ : ℝ) (n : ℕ) (l : Link 4 n) (U : Field (doubleIndex n)) :
    regularRemainder u θ n l U+complementRemainder u θ n l U=remainder u (mean U l) :=by
  simp only [regularRemainder,complementRemainder,ContinuousMap.coe_mk]
  ring

lemma remainder_exponential_split (u θ : ℝ) (n : ℕ) (L : Finset (Link 4 n)) (U : Field (doubleIndex n)) :
    Real.exp (-(∑l∈L,remainder u (mean U l)))=
      Real.exp (insertion u θ (-1) n L U)*Real.exp (-(∑l∈L,complementRemainder u θ n l U)) :=by
  rw [←Real.exp_add,insertion_apply]
  congr 1
  simp_rw [←remainder_split u θ n _ U]
  rw [sum_add_distrib]
  ring

lemma regularRemainder_nonzero {u θ : ℝ} (hu : 848<u) (hθ : 0<θ) :
    ∃U : Field (doubleIndex 0),regularRemainder u θ 0 ((0 : Site 4 0),(3 : Fin 4)) U<0 :=by
  let ε:=min (θ^2/8) (1/4096)
  have hε : 0<ε:=lt_min (by positivity) (by norm_num)
  obtain ⟨U,hU,_,hR⟩:=nonzero_regular_remainder hu hε (min_le_right _ _)
  refine ⟨U,?_⟩
  have hχ:=regularCutoff_one hθ ((0 : Site 4 0),(3 : Fin 4)) U
    (fun p _=>(hU p).trans (min_le_left _ _))
  simpa only [regularRemainder,ContinuousMap.coe_mk,hχ,one_mul] using hR

open WilsonReferenceBoundaryLocality

def collarPrice : ℝ:=normalizationPrice*bufferVolumeCoefficient
lemma collarPrice_pos : 0<collarPrice:=by
  unfold collarPrice bufferVolumeCoefficient
  positivity [normalizationPrice_pos,bufferLogCoefficient_pos]

theorem logarithmic_collar_normalization {β s u p t : ℝ} (hβ : 1≤β) (hs : 4*β≤s)
    (hu : 0≤u) (huβ : u≤8*β) (hp : 0<p) (hcap : regularityPrice*p^4≤β) (ht : |t|≤1)
    (n : ℕ) (B : Finset (Link 4 n)) :
    |Real.log (∫U,Real.exp (insertion u (p/Real.sqrt β) t n
        (WilsonPatchGeometry.ballFamily (conditionalBuffer β) B) U)
      ∂fineLaw n (WilsonGeneratedSourceEntry.density n β s))|≤
      (collarPrice/β)*(1+Real.log β)^4*(B.card:ℝ) :=by
  have h:=abs_log_regular_partition hβ hs hu huβ hp hcap ht n
    (WilsonPatchGeometry.ballFamily (conditionalBuffer β) B)
  have hc:=mul_le_mul_of_nonneg_left (card_conditionalBuffer hβ B)
    (show 0≤normalizationPrice/β by positivity [normalizationPrice_pos])
  exact h.trans (hc.trans_eq (by unfold collarPrice;ring))

theorem collar_price_absorption {β s u p0 t δ : ℝ} (hβ : 1≤β) (hs : 4*β≤s)
    (hu : 0≤u) (huβ : u≤8*β) (hp0 : 0<p0) (hδ : 0<δ)
    (hcap : regularityPrice*(p0*(1+Real.log β)^2)^4≤β)
    (hprice : collarPrice/(δ*p0^2)≤β) (ht : |t|≤1)
    (n : ℕ) (B : Finset (Link 4 n)) :
    |Real.log (∫U,Real.exp (insertion u ((p0*(1+Real.log β)^2)/Real.sqrt β) t n
        (WilsonPatchGeometry.ballFamily (conditionalBuffer β) B) U)
      ∂fineLaw n (WilsonGeneratedSourceEntry.density n β s))|≤
      δ*(p0*(1+Real.log β)^2)^2*(B.card:ℝ) :=by
  have hβ0 : 0<β:=by linarith only [hβ]
  have hlog : 0<1+Real.log β:=by linarith only [Real.log_nonneg hβ]
  have h:=logarithmic_collar_normalization hβ hs hu huβ (mul_pos hp0 (sq_pos_of_pos hlog)) hcap ht n B
  have hm:=(div_le_iff₀ (mul_pos hδ (sq_pos_of_pos hp0))).mp hprice
  have hh : collarPrice/β≤δ*p0^2:=(div_le_iff₀ hβ0).mpr (by nlinarith only [hm])
  exact h.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hh (show 0≤(1+Real.log β)^4 by positivity))
    (Nat.cast_nonneg B.card)).trans_eq (by ring))

theorem exists_frozen_collar_window (p0 δ : ℝ) (hp0 : 0<p0) (hδ : 0<δ) :
    ∃B : ℝ,2≤B ∧ ∀β : ℝ,B≤β→∀n : ℕ,∀S : Finset (Link 4 n),∀t : ℝ,|t|≤1→
      |Real.log (∫U,Real.exp (insertion (4*β) ((p0*(1+Real.log β)^2)/Real.sqrt β) t n
          (WilsonPatchGeometry.ballFamily (conditionalBuffer β) S) U)
        ∂fineLaw n (WilsonGeneratedSourceEntry.density n β (4*β)))|≤
        δ*(p0*(1+Real.log β)^2)^2*(S.card:ℝ) :=by
  have hδ0 : 0<(233371074560:ℝ)/regularityPrice:=div_pos (by norm_num) regularityPrice_pos
  obtain ⟨B0,hB0,hwindow⟩:=WilsonKernelCompletion.exists_thermal_spatial_window
    (a:=0) (η:=0) hp0.le hδ0
  refine ⟨max B0 (collarPrice/(δ*p0^2)),hB0.trans (le_max_left _ _),?_⟩
  intro β hβ n S t ht
  have hβB : B0≤β:=(le_max_left _ _).trans hβ
  have hβ1 : 1≤β:=by linarith only [hB0,hβB]
  have hβ0 : 0<β:=by linarith only [hβ1]
  have hb : β/2≤β:=by linarith only [hβ0]
  have hw:=(hwindow β hβB β hb).2
  simp only [mul_zero,add_zero,Real.exp_zero,mul_one] at hw
  have hcap : regularityPrice*(p0*(1+Real.log β)^2)^4≤β:=by
    rw [abs_of_pos (mul_pos hp0 (sq_pos_of_pos (by linarith only [Real.log_nonneg hβ1] : 0<1+Real.log β)))] at hw
    have hm:=(div_le_div_iff₀ hβ0 regularityPrice_pos).mp hw
    norm_num [regularityPrice,remainderSize] at hm ⊢
    nlinarith only [hm]
  exact collar_price_absorption hβ1 (le_refl _) (by positivity) (by linarith only [hβ0]) hp0 hδ hcap
    ((le_max_right _ _).trans hβ) ht n S

end Mettapedia.QuantumTheory.YangMills.WilsonGeneratedRegularNormalization
