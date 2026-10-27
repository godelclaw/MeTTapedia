import Mettapedia.QuantumTheory.YangMills.WilsonCoherentConcentration
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedCoherence

/-!
# Fine curvature coordinates and the actual averaged Wilson source

The common-endpoint block retains parallel transports. Equality of bare
fine plaquette holonomies is therefore a stronger factorization test than
gauge invariance. Homogeneous two-color fields give an exact finite-cell
test with the implementing sixteen paths and their prescribed polar means.

On every implementing torus, two explicitly regular, gauge-inequivalent
fields have equal group-valued fine plaquette holonomies and different
selected coherent sources. Link and fine plaquette chords are at most
`1/512`, and all path-mean norms are at least one half. Thus no function
of the bare fine plaquette array represents this source on that set.

This does not refute a gauge-fixed curvature-coordinate dictionary, an
energy domination, or a conditional variance estimate. A derivative
factorization requires its own proof, with parallel transports retained.
No probability law or nonlinear integration stability is estimated here.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
noncomputable section
open Finset
open scoped Classical Quaternion

namespace Mettapedia.QuantumTheory.YangMills.WilsonCurvatureFactorization
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonBlockPilot SU2WilsonCoordinates
open SU2WilsonBlockIntegration SU2WilsonAveragedPaths SU2WilsonAveragedHomogeneous
open SU2WilsonAveragedCoherence WilsonCoherentConcentration

def tuple (A B : SU2) : Fin 4→SU2 := ![A,B,1,1]

def constantField (n : ℕ) (A B : SU2) : SU2WilsonAveragedBlock.Field n :=
  fun l=>tuple A B l.2

def plane01 : Plane 4 := ⟨(0,1),by decide⟩
def plaquette01 (n : ℕ) : Plaquette 4 n := (0,plane01)

def fineCurvature {n : ℕ} (U : SU2WilsonAveragedBlock.Field n) : Plaquette 4 n→SU2 :=
  fun p=>holonomy (fun i=>U (linkAt p i))

lemma constantField_curvature (n : ℕ) (A B : SU2) (p : Plaquette 4 n) :
    fineCurvature (constantField n A B) p=
      if p.2=plane01 then A*B*A⁻¹*B⁻¹ else 1 := by
  rcases p with ⟨x,⟨⟨μ,ν⟩,hμν⟩⟩
  fin_cases μ <;> fin_cases ν
  all_goals norm_num at hμν
  all_goals simp [fineCurvature,constantField,tuple,holonomy,linkAt,plane01]

lemma source_constant (n : ℕ) (A B : SU2)
    (h0 : homogeneousMean (tuple A B) 0≠0)
    (h1 : homogeneousMean (tuple A B) 1≠0) :
    coherentSource {plaquette01 n} (constantField (doubleIndex n) A B)=
      Quaternion.normSq (homogeneousMean (tuple A B) 0*homogeneousMean (tuple A B) 1-
        homogeneousMean (tuple A B) 1*homogeneousMean (tuple A B) 0)/
      (Quaternion.normSq (homogeneousMean (tuple A B) 0)*
        Quaternion.normSq (homogeneousMean (tuple A B) 1)) := by
  simp only [coherentSource,sum_singleton,coherentChord,WilsonAveragedSmallLarge.plaquetteChord_sq]
  have he (l : Link 4 n) : SU2WilsonAveragedJets.block (constantField (doubleIndex n) A B) l=
      SU2WilsonAveragedJets.polar (homogeneousMean (tuple A B) l.2) :=
    congrArg SU2WilsonAveragedJets.polar (mean_constant (tuple A B) l)
  simp only [he,plaquette01,plane01,holonomy,linkAt]
  change 2*potential (SU2WilsonAveragedJets.polar (homogeneousMean (tuple A B) 0)*
    SU2WilsonAveragedJets.polar (homogeneousMean (tuple A B) 1)*
    (SU2WilsonAveragedJets.polar (homogeneousMean (tuple A B) 0))⁻¹*
    (SU2WilsonAveragedJets.polar (homogeneousMean (tuple A B) 1))⁻¹)=_
  rw [polar_commutator _ _ h0 h1]
  ring

/-- A normalized sum of imaginary parts interchanges two unit
quaternions with the same real part. -/
lemma polar_intertwines (P Q : SU2) (hre : (quaternion P).re=(quaternion Q).re)
    (hne : (quaternion P).im+(quaternion Q).im≠0) :
    let g := SU2WilsonAveragedJets.polar ((quaternion P).im+(quaternion Q).im)
    g*P*g⁻¹=Q := by
  let w := (quaternion P).im+(quaternion Q).im
  have hi : w*quaternion P=quaternion Q*w := by
    have hp := normSq_quaternion P
    have hq := normSq_quaternion Q
    simp only [Quaternion.normSq_def'] at hp hq
    apply Quaternion.ext <;>
      simp only [w,Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul,
        Quaternion.re_add,Quaternion.imI_add,Quaternion.imJ_add,Quaternion.imK_add,
        Quaternion.re_im,Quaternion.imI_im,Quaternion.imJ_im,Quaternion.imK_im]
    all_goals rw [hre] at hp ⊢;nlinarith only [hp,hq]
  dsimp only
  have hg : SU2WilsonAveragedJets.polar w*P=Q*SU2WilsonAveragedJets.polar w := by
    apply quaternion_injective
    rw [quaternion_mul,quaternion_mul,SU2WilsonAveragedJets.quaternion_polar hne]
    simp only [smul_mul_assoc,mul_smul_comm]
    exact congrArg (fun q : ℍ=>‖w‖⁻¹ • q) hi
  change SU2WilsonAveragedJets.polar w*P*(SU2WilsonAveragedJets.polar w)⁻¹=Q
  rw [hg]
  group

def axisA : SU2 := unitOfNormSq
  (⟨16777215/16777217,8192/16777217,0,0⟩ : ℍ) (by norm_num [Quaternion.normSq_def'])
def axisB : SU2 := unitOfNormSq
  (⟨4194303/4194305,0,4096/4194305,0⟩ : ℍ) (by norm_num [Quaternion.normSq_def'])
def swappedA : SU2 := unitOfNormSq
  (⟨4194303/4194305,4096/4194305,0,0⟩ : ℍ) (by norm_num [Quaternion.normSq_def'])
def swappedB : SU2 := unitOfNormSq
  (⟨16777215/16777217,0,8192/16777217,0⟩ : ℍ) (by norm_num [Quaternion.normSq_def'])

private lemma axisA_quaternion : quaternion axisA=
    (⟨16777215/16777217,8192/16777217,0,0⟩ : ℍ) := quaternion_unitOfNormSq _ _
private lemma axisB_quaternion : quaternion axisB=
    (⟨4194303/4194305,0,4096/4194305,0⟩ : ℍ) := quaternion_unitOfNormSq _ _
private lemma swappedA_quaternion : quaternion swappedA=
    (⟨4194303/4194305,4096/4194305,0,0⟩ : ℍ) := quaternion_unitOfNormSq _ _
private lemma swappedB_quaternion : quaternion swappedB=
    (⟨16777215/16777217,0,8192/16777217,0⟩ : ℍ) := quaternion_unitOfNormSq _ _

def originalLoop : SU2 := axisA*axisB*axisA⁻¹*axisB⁻¹
def swappedLoop : SU2 := swappedA*swappedB*swappedA⁻¹*swappedB⁻¹

lemma loops_re : (quaternion originalLoop).re=(quaternion swappedLoop).re := by
  simp only [originalLoop,swappedLoop,quaternion_mul,
    SU2WilsonAveragedLinearization.quaternion_inv_star,
    axisA_quaternion,axisB_quaternion,swappedA_quaternion,swappedB_quaternion]
  norm_num [
    Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul,
    Quaternion.re_star,Quaternion.imI_star,Quaternion.imJ_star,Quaternion.imK_star]

lemma loop_im_sum_ne : (quaternion swappedLoop).im+(quaternion originalLoop).im≠0 := by
  intro h
  have hh := congrArg QuaternionAlgebra.imK h
  simp only [originalLoop,swappedLoop,quaternion_mul,
    SU2WilsonAveragedLinearization.quaternion_inv_star,
    axisA_quaternion,axisB_quaternion,swappedA_quaternion,swappedB_quaternion] at hh
  norm_num [
    Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul,
    Quaternion.re_star,Quaternion.imI_star,Quaternion.imJ_star,Quaternion.imK_star] at hh

def matchingFrame : SU2 :=
  SU2WilsonAveragedJets.polar ((quaternion swappedLoop).im+(quaternion originalLoop).im)

lemma matchingFrame_loop : matchingFrame*swappedLoop*matchingFrame⁻¹=originalLoop :=
  polar_intertwines swappedLoop originalLoop loops_re.symm loop_im_sum_ne

lemma original_means (μ : Fin 4) :
    (1/2:ℝ)≤‖homogeneousMean (tuple axisA axisB) μ‖ := by
  have hs (i : Fin 4) : (15/16:ℝ)≤(quaternion (tuple axisA axisB i)).re^2 := by
    fin_cases i <;> norm_num [tuple,axisA_quaternion,axisB_quaternion,quaternion_one]
  have h := homogeneousMean_norm_lower (tuple axisA axisB) hs μ
  rw [Quaternion.normSq_eq_norm_mul_self] at h
  nlinarith only [h,hs μ,norm_nonneg (homogeneousMean (tuple axisA axisB) μ)]

lemma swapped_means (μ : Fin 4) :
    (1/2:ℝ)≤‖homogeneousMean (tuple swappedA swappedB) μ‖ := by
  have hs (i : Fin 4) : (15/16:ℝ)≤(quaternion (tuple swappedA swappedB i)).re^2 := by
    fin_cases i <;> norm_num [tuple,swappedA_quaternion,swappedB_quaternion,quaternion_one]
  have h := homogeneousMean_norm_lower (tuple swappedA swappedB) hs μ
  rw [Quaternion.normSq_eq_norm_mul_self] at h
  nlinarith only [h,hs μ,norm_nonneg (homogeneousMean (tuple swappedA swappedB) μ)]

lemma means_ne_zero (μ : Fin 4) :
    homogeneousMean (tuple axisA axisB) μ≠0 ∧
      homogeneousMean (tuple swappedA swappedB) μ≠0 := by
  constructor
  · apply norm_ne_zero_iff.mp
    linarith only [original_means μ]
  · apply norm_ne_zero_iff.mp
    linarith only [swapped_means μ]

private lemma chord_conjugate (g U : SU2) :
    ‖quaternion (g*U*g⁻¹)-1‖=‖quaternion U-1‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_quaternion_sub_one_sq,norm_quaternion_sub_one_sq,WilsonBianchi.potential_conjugate]

lemma tuple_link_chords (μ : Fin 4) :
    ‖quaternion (tuple axisA axisB μ)-1‖≤(1/512:ℝ) ∧
      ‖quaternion (tuple swappedA swappedB μ)-1‖≤(1/512:ℝ) := by
  have h (A B : SU2) (hs : ∀i : Fin 4,2*potential (tuple A B i)≤(1/512:ℝ)^2) :
      ‖quaternion (tuple A B μ)-1‖≤(1/512:ℝ) := by
    have hh := hs μ
    rw [←norm_quaternion_sub_one_sq] at hh
    nlinarith only [hh,norm_nonneg (quaternion (tuple A B μ)-1)]
  constructor <;> apply h
  all_goals intro i;fin_cases i <;>
    norm_num [tuple,Thermal.potential_eq,scalar_eq_quaternion_re,
      axisA_quaternion,axisB_quaternion,swappedA_quaternion,swappedB_quaternion,quaternion_one]

lemma originalLoop_chord : ‖quaternion originalLoop-1‖≤(1/512:ℝ) := by
  have hh : 2*potential originalLoop≤(1/512:ℝ)^2 := by
    simp only [originalLoop,Thermal.potential_eq,scalar_eq_quaternion_re,quaternion_mul,
      SU2WilsonAveragedLinearization.quaternion_inv_star,axisA_quaternion,axisB_quaternion]
    norm_num [Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul,
      Quaternion.re_star,Quaternion.imI_star,Quaternion.imJ_star,Quaternion.imK_star]
  rw [←norm_quaternion_sub_one_sq] at hh
  nlinarith only [hh,norm_nonneg (quaternion originalLoop-1)]

lemma swapped_sources_differ (n : ℕ) :
    coherentSource {plaquette01 n} (constantField (doubleIndex n) axisA axisB)≠
      coherentSource {plaquette01 n} (constantField (doubleIndex n) swappedA swappedB) := by
  rw [source_constant n axisA axisB (means_ne_zero 0).1 (means_ne_zero 1).1,
    source_constant n swappedA swappedB (means_ne_zero 0).2 (means_ne_zero 1).2]
  norm_num [homogeneousMean,frameList,frames,frameAverage,tuple,quaternion_one,
    axisA_quaternion,axisB_quaternion,swappedA_quaternion,swappedB_quaternion,pow_two,
    Quaternion.normSq_def',Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul,
    Quaternion.re_sub,Quaternion.imI_sub,Quaternion.imJ_sub,Quaternion.imK_sub,
    Quaternion.re_add,Quaternion.imI_add,Quaternion.imJ_add,Quaternion.imK_add,
    Quaternion.re_smul,Quaternion.imI_smul,Quaternion.imJ_smul,Quaternion.imK_smul,
    Quaternion.re_star,Quaternion.imI_star,Quaternion.imJ_star,Quaternion.imK_star,smul_eq_mul]

def originalField (n : ℕ) : SU2WilsonAveragedBlock.Field (doubleIndex n) :=
  constantField (doubleIndex n) axisA axisB

def comparisonField (n : ℕ) : SU2WilsonAveragedBlock.Field (doubleIndex n) :=
  gaugeAct (fun _=>matchingFrame) (constantField (doubleIndex n) swappedA swappedB)

/-- The bare group-valued plaquette data agree at every fine site and plane. -/
theorem fields_same_curvature (n : ℕ) : fineCurvature (originalField n)=fineCurvature (comparisonField n) := by
  funext p
  change fineCurvature (constantField (doubleIndex n) axisA axisB) p=
    holonomy (fun i=>gaugeAct (fun _=>matchingFrame)
      (constantField (doubleIndex n) swappedA swappedB) (linkAt p i))
  rw [holonomy_gaugeAct,←fineCurvature,constantField_curvature,constantField_curvature]
  split_ifs
  · exact matchingFrame_loop.symm
  · group

private lemma source_gauge {n : ℕ} (S : Finset (Plaquette 4 n))
    (U : SU2WilsonAveragedBlock.Field (doubleIndex n))
    (hU : ∀l,mean U l≠0) (g : Site 4 (doubleIndex n)→SU2) :
    coherentSource S (gaugeAct g U)=coherentSource S U := by
  apply sum_congr rfl
  intro p _
  simp only [coherentChord,WilsonAveragedSmallLarge.plaquetteChord_sq,
    SU2WilsonAveragedJets.block_gauge g U hU,holonomy_gaugeAct,WilsonBianchi.potential_conjugate]

/-- Equal fine plaquette holonomies do not determine this actual block source. -/
theorem fields_sources_differ (n : ℕ) :
    coherentSource {plaquette01 n} (originalField n)≠
      coherentSource {plaquette01 n} (comparisonField n) := by
  have hm (l : Link 4 n) : mean (constantField (doubleIndex n) swappedA swappedB) l≠0 := by
    rw [show mean (constantField (doubleIndex n) swappedA swappedB) l=
      homogeneousMean (tuple swappedA swappedB) l.2 from mean_constant (tuple swappedA swappedB) l]
    exact (means_ne_zero l.2).2
  rw [comparisonField,source_gauge _ _ hm]
  exact swapped_sources_differ n

/-- Both witnesses have small link chords, small fine plaquette chords,
and all sixteen-path mean norms at least one half. -/
theorem fields_regular (n : ℕ) :
    (∀e,‖quaternion (originalField n e)-1‖≤(1/512:ℝ)) ∧
    (∀e,‖quaternion (comparisonField n e)-1‖≤(1/512:ℝ)) ∧
    (∀p,‖quaternion (fineCurvature (originalField n) p)-1‖≤(1/512:ℝ)) ∧
    (∀p,‖quaternion (fineCurvature (comparisonField n) p)-1‖≤(1/512:ℝ)) ∧
    (∀l, (1/2:ℝ)≤‖mean (originalField n) l‖) ∧
    (∀l, (1/2:ℝ)≤‖mean (comparisonField n) l‖) := by
  have hf (p : Plaquette 4 (doubleIndex n)) :
      ‖quaternion (fineCurvature (originalField n) p)-1‖≤(1/512:ℝ) := by
    rw [originalField,constantField_curvature]
    split_ifs
    · exact originalLoop_chord
    · simp only [quaternion_one,sub_self,norm_zero];norm_num
  refine ⟨(fun e=>(tuple_link_chords e.2).1),?_,hf,?_,?_,?_⟩
  · intro e
    change ‖quaternion (matchingFrame*tuple swappedA swappedB e.2*matchingFrame⁻¹)-1‖≤_
    rw [chord_conjugate]
    exact (tuple_link_chords e.2).2
  · intro p
    rw [←fields_same_curvature n]
    exact hf p
  · intro l
    rw [originalField,show mean (constantField (doubleIndex n) axisA axisB) l=
      homogeneousMean (tuple axisA axisB) l.2 from mean_constant (tuple axisA axisB) l]
    exact original_means l.2
  · intro l
    rw [comparisonField,mean_gauge,norm_mul,norm_mul,norm_quaternion,norm_quaternion]
    simp only [one_mul,inv_one,mul_one]
    rw [show mean (constantField (doubleIndex n) swappedA swappedB) l=
      homogeneousMean (tuple swappedA swappedB) l.2 from mean_constant (tuple swappedA swappedB) l]
    exact swapped_means l.2

/-- The witness is not a choice of gauge representative of one field. -/
theorem fields_not_gauge_related (n : ℕ) :
    ¬∃g : Site 4 (doubleIndex n)→SU2,comparisonField n=gaugeAct g (originalField n) := by
  rintro ⟨g,hg⟩
  have hm (l : Link 4 n) : mean (originalField n) l≠0 := by
    apply norm_ne_zero_iff.mp
    linarith only [(fields_regular n).2.2.2.2.1 l]
  exact fields_sources_differ n (by rw [hg,source_gauge _ _ hm])

/-- No function of the complete array of bare fine plaquette holonomies
represents the selected coherent source on all fine configurations. -/
theorem not_factors_through_fineCurvature (n : ℕ) :
    ¬∃f : (Plaquette 4 (doubleIndex n)→SU2)→ℝ,
      ∀U : SU2WilsonAveragedBlock.Field (doubleIndex n),
        coherentSource {plaquette01 n} U=f (fineCurvature U) := by
  rintro ⟨f,hf⟩
  exact fields_sources_differ n (by rw [hf,hf,fields_same_curvature n])

/-- The factorization already fails on configurations with these explicit
regularity bounds; this is not caused by zero path means. -/
theorem not_regular_factors_through_fineCurvature (n : ℕ) :
    ¬∃f : (Plaquette 4 (doubleIndex n)→SU2)→ℝ,
      ∀U : SU2WilsonAveragedBlock.Field (doubleIndex n),
        (∀e,‖quaternion (U e)-1‖≤(1/512:ℝ))→
        (∀p,‖quaternion (fineCurvature U p)-1‖≤(1/512:ℝ))→
        (∀l,(1/2:ℝ)≤‖mean U l‖)→
        coherentSource {plaquette01 n} U=f (fineCurvature U) := by
  rintro ⟨f,hf⟩
  have h := fields_regular n
  exact fields_sources_differ n (by
    rw [hf _ h.1 h.2.2.1 h.2.2.2.2.1,
      hf _ h.2.1 h.2.2.2.1 h.2.2.2.2.2,fields_same_curvature n])

end Mettapedia.QuantumTheory.YangMills.WilsonCurvatureFactorization
