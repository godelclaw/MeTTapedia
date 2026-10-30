/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonCurrentHessianRemainder
import Mettapedia.QuantumTheory.YangMills.WilsonRootNoiseBirth
import Mettapedia.QuantumTheory.YangMills.WilsonKineticLocality
import Mettapedia.Analysis.ExponentialMoments

/-!
# Physical sources for current Wilson score profiles

The active input of a coarsest Wilson score consists of its first two
independent root layers. The local one-step displacement estimate is reused
with every ordered path and the actual kernel mismatch. It gives a positive
physical insertion `activeEnergy` such that, on the principal root domain,
`norm(activeProjection B i)^2 <= 8*activeEnergy V B i`.
Its constituents are actual nearby plaquette potentials and soft gaps.
One step uses at most 264 plaquettes; the second-layer insertion also keeps
the parent mismatch. Finer histories stay in the probability law.

For arbitrary source frames, the nonnegative loads have total mass at most
`2211*mass(A)`. More precisely, for every `eta>=0`, before volume, finite
depth and frames, their exponential spatial mass is bounded by
`2211*exp(4*eta)` times the correspondingly weighted source mass. They vanish
beyond distance four from the selected roots. These are input-load estimates;
distances use the existing root origins in the current coarse circle-sup
metric. No locality of the solved correction's output is asserted.

Every factor touching selected coarsest roots uses active roots only.
Failure of radius-r regularity forces its physical insertion F above r^2/8.
Under the SAME full normalized complementary Haar law, this proves

`E badProfile <= (16/t)*exp(-t*r^2/16)*sum_f w_f E exp(t*F_f)`.

Here `w_f` is the squared masked source frame. Each exponential moment is
identified with the actual source-modified partition divided by the original
partition, retaining all finer histories and kernel normalizers. A Gaussian
moment or a forward joint-law estimate is not substituted.

Consequently, IF the touching-factor ratios at t=rho*beta are at most exp(h),
then `beta*E badProfile <= (1072/rho)*exp(h-rho*beta*r^2/16)*mass(A)`.
For `0<b<=beta`, radius p/sqrt(b) gives the exponent `h-rho*p^2/16`.
Combining this with the existing actual correction moment retains its signed
bad-correction energy and adds only
`(9648/rho)*T(2*p^2)*exp(h-rho*p^2/16)*mass(A)` to the regular budget.
The latter comparison also needs `beta<=2*b` and `b>=(66*p)^2`.
Its law has identity retained field, selected coordinates zero and zero
complementary shift; 4<=alpha<=8 and beta>=1 precede volume and depth.
The existing actual mean-preserving coefficient witness supplies its solve.

Choosing rho,h uniformly before volume and depth remains an analytic
obligation. Common raw beta,alpha are unchanged throughout the history.
This is a local
source reduction, not a payment of that bound, the signed output remainder
or the full marginal reserve. Curved/moving centres, winding data, the actual
kinetic-relative source constant and normalized region interfaces remain.
Source bounds must be derived from the current generated form, with uniform
constants, rather than multiplied through successive kernels.

Finally, a flat fine field has zero Wilson curvature but rooted noise energy
one, principal logarithm pi/2 and soft gap one relative to the identity
retained field. Thus bare curvature cannot dominate the rooted displacement:
the kernel mismatch is necessary. The mixed-source programme retains this
kernel cost; the example does not refute that programme.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
noncomputable section
open Finset Set Filter MeasureTheory
open scoped Classical Quaternion Topology ContDiff InnerProductSpace


namespace Mettapedia.QuantumTheory.YangMills.WilsonCurrentSourceGeometry
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge
open SU2WilsonCoordinates SU2WilsonBlockPilot SU2WilsonBlockIntegration
open SU2WilsonAveragedBlock SU2WilsonAveragedRooted SU2WilsonAveragedClassical
open SU2WilsonAveragedCurvature
open SU2WilsonAveragedPaths SU2WilsonAveragedFiniteEnergy SU2WilsonAveragedEntropy
open SU2WilsonAveragedRootedHistory SU2WilsonAveragedFixedRoot SU2WilsonAveragedHaarHistory
open SU2WilsonAveragedRegional SU2WilsonAveragedHaarFrames SU2WilsonAveragedLaplace
open SU2WilsonAveragedResolvent
open WilsonRootNoiseBirth WilsonBoundaryScoreForcing WilsonCurrentScoreForcing
open WilsonCurrentScoreNormalForm WilsonCurrentScoreEnergy WilsonCurrentScoreRemainder
open WilsonHaarCorrectionMoments WilsonHaarCompensation
open WilsonCurrentWard
open SU2WilsonAveragedRelativeEntropy Mettapedia.ProbabilityTheory.LocalConvexity
open Mettapedia.ProbabilityTheory.LogConcave

def oneStepEnergy {n : ℕ} (V : Field n) (U : Field (doubleIndex n))
    (e : Link 4 (doubleIndex n)) : ℝ:=
  128*(∑p∈linkNeighborhood e,potential (holonomy (fun i=>U (linkAt p i))))+
  1536*(∑p∈meanCurvatureNeighborhood (coarseLink e),potential (holonomy (fun i=>U (linkAt p i))))+
  4*softGap V U (coarseLink e)

lemma oneStepEnergy_nonneg {n : ℕ} (V : Field n) (U : Field (doubleIndex n))
    (e : Link 4 (doubleIndex n)) : 0≤oneStepEnergy V U e:=by
  unfold oneStepEnergy
  exact add_nonneg
    (add_nonneg (mul_nonneg (by norm_num) (sum_nonneg (fun p _=>(potential_bounds _).1)))
      (mul_nonneg (by norm_num) (sum_nonneg (fun p _=>(potential_bounds _).1))))
    (mul_nonneg (by norm_num) (softGap_nonneg V U (coarseLink e)))

lemma noiseEnergy_le_oneStepEnergy {n : ℕ} (V : Field n) (U : Field (doubleIndex n))
    (e : Link 4 (doubleIndex n)) : noiseEnergy V U e≤oneStepEnergy V U e:=by
  have h:=noiseEnergy_local_le V U e
  have hm:=meanDefect_local_curvature_le U (coarseLink e)
  unfold oneStepEnergy
  linarith only [h,hm]

lemma continuous_oneStepEnergy {n : ℕ} (e : Link 4 (doubleIndex n)) :
    Continuous (fun p : Field n×Field (doubleIndex n)=>oneStepEnergy p.1 p.2 e):=by
  unfold oneStepEnergy softGap
  simp_rw [←SU2WilsonAssembly.ScaleTwo.plaquetteAction_apply]
  fun_prop

lemma relative_reference_potential_le {n : ℕ} (P R : Field n)
    (e : Link 4 (doubleIndex n)) :
    potential (referenceLift P e*(referenceLift R e)⁻¹)≤
      potential (P (coarseLink e)*(R (coarseLink e))⁻¹):=by
  unfold referenceLift
  split_ifs
  · rfl
  · simpa only [inv_one,mul_one,(potential_zero_iff (1:SU2)).mpr rfl] using
      (potential_bounds (P (coarseLink e)*(R (coarseLink e))⁻¹)).1

lemma noiseEnergy_change_reference {n : ℕ} (P R : Field n) (U : Field (doubleIndex n))
    (e : Link 4 (doubleIndex n)) :
    noiseEnergy R U e≤2*noiseEnergy P U e+
      2*potential (P (coarseLink e)*(R (coarseLink e))⁻¹):=by
  have h:=SU2WilsonAveragedDissipation.potential_mul_triangle
    (gaugeFix U e*(referenceLift P e)⁻¹) (referenceLift P e*(referenceLift R e)⁻¹)
  have he : (gaugeFix U e*(referenceLift P e)⁻¹)*
      (referenceLift P e*(referenceLift R e)⁻¹)=gaugeFix U e*(referenceLift R e)⁻¹:=by group
  rw [he] at h
  have hr:=relative_reference_potential_le P R e
  unfold noiseEnergy noise
  linarith only [h,hr]

lemma norm_sq_le_potential {B : Vector} (hB : ‖B‖≤Real.pi) :
    ‖B‖^2≤8*potential (expChart B):=by
  have h:=SU2HaarLaplace.potential_expChart_lower hB
  have hπ : 0<Real.pi^2:=sq_pos_of_pos Real.pi_pos
  have hh:=mul_le_mul_of_nonneg_left h hπ.le
  have he : Real.pi^2*(2/Real.pi^2*‖B‖^2)=2*‖B‖^2:=by field_simp
  rw [he] at hh
  have hπ16 : Real.pi^2≤16:=by nlinarith [Real.pi_le_four,Real.pi_pos]
  have hp:=mul_le_mul_of_nonneg_right hπ16 (potential_bounds (expChart B)).1
  nlinarith only [hh,hp]

lemma rooted_coordinate_energy (n : ℕ) (V : Field n) (B : Tangent n) (i : RootIndex n) :
    potential (expChart (B i))≤oneStepEnergy V (rootedChart n V B) (rootLink n i):=by
  have h:=noiseEnergy_le_oneStepEnergy V (rootedChart n V B) (rootLink n i)
  rw [rootedChart,noiseEnergy_rootLink] at h
  exact h

lemma second_coordinate_energy (n : ℕ) (V : Field n)
    (B : HistoryTangent n 1) (i : RootIndex (doubleIndex n)) :
    potential (expChart (B (.inr i)))≤
      2*oneStepEnergy (rootedChart n V (fun k=>B (.inl k)))
        (rootedChart (doubleIndex n) (referenceLift V) (fun k=>B (.inr k)))
        (rootLink (doubleIndex n) i)+
      2*oneStepEnergy V (rootedChart n V (fun k=>B (.inl k)))
        (coarseLink (rootLink (doubleIndex n) i)):=by
  let P:=rootedChart n V (fun k=>B (.inl k))
  let U:=rootedChart (doubleIndex n) (referenceLift V) (fun k=>B (.inr k))
  let e:=rootLink (doubleIndex n) i
  have h:=noiseEnergy_change_reference P (referenceLift V) U e
  have hP:=gaugeFix_rootedChart n V (fun k=>B (.inl k))
  have he : potential (P (coarseLink e)*(referenceLift V (coarseLink e))⁻¹)=
      noiseEnergy V P (coarseLink e):=by
    unfold noiseEnergy noise
    dsimp only [P]
    rw [hP]
  rw [he] at h
  have hroot : noiseEnergy (referenceLift V) U e=potential (expChart (B (.inr i))):=by
    exact noiseEnergy_rootLink (doubleIndex n) (referenceLift V) _ i
  rw [hroot] at h
  have h1:=noiseEnergy_le_oneStepEnergy P U e
  have h0:=noiseEnergy_le_oneStepEnergy V P (coarseLink e)
  change _≤2*oneStepEnergy P U e+2*oneStepEnergy V P (coarseLink e)
  linarith only [h,h1,h0]

def activeEnergy (n : ℕ) : (j : ℕ)→Field n→HistoryTangent n j→NoiseIndex n j→ℝ
  | 0,V,B,i=>oneStepEnergy V (rootedChart n V B) (rootLink n i)
  | 1,V,B,.inl i=>oneStepEnergy V (rootedChart n V (fun k=>B (.inl k))) (rootLink n i)
  | 1,V,B,.inr i=>
      2*oneStepEnergy (rootedChart n V (fun k=>B (.inl k)))
        (rootedChart (doubleIndex n) (referenceLift V) (fun k=>B (.inr k)))
        (rootLink (doubleIndex n) i)+
      2*oneStepEnergy V (rootedChart n V (fun k=>B (.inl k)))
        (coarseLink (rootLink (doubleIndex n) i))
  | j+2,V,B,.inl i=>activeEnergy n (j+1) V (olderL n (j+1) B) i
  | _+2,_V,_B,.inr _i=>0

lemma activeEnergy_nonneg (n : ℕ) : ∀j (V : Field n) (B : HistoryTangent n j)
    (i : NoiseIndex n j),0≤activeEnergy n j V B i:=by
  intro j
  induction j with
  | zero=>intro V B i;exact oneStepEnergy_nonneg _ _ _
  | succ j ih=>
    cases j with
    | zero=>
      intro V B i
      cases i <;> dsimp only [activeEnergy]
      · exact oneStepEnergy_nonneg _ _ _
      · exact add_nonneg (mul_nonneg (by norm_num) (oneStepEnergy_nonneg _ _ _))
          (mul_nonneg (by norm_num) (oneStepEnergy_nonneg _ _ _))
    | succ j=>
      intro V B i
      cases i with
      | inl i=>exact ih V _ i
      | inr i=>exact le_rfl

lemma active_norm_sq_le_energy (n : ℕ) : ∀j (V : Field n) (B : HistoryTangent n j)
    (i : NoiseIndex n j),‖B i‖≤Real.pi→
      ‖activeProjection n j B i‖^2≤8*activeEnergy n j V B i:=by
  intro j
  induction j with
  | zero=>
    intro V B i hB
    exact (norm_sq_le_potential hB).trans (mul_le_mul_of_nonneg_left (rooted_coordinate_energy n V B i) (by norm_num))
  | succ j ih=>
    cases j with
    | zero=>
      intro V B i hB
      cases i with
      | inl i=>
        exact (norm_sq_le_potential hB).trans (mul_le_mul_of_nonneg_left
          (rooted_coordinate_energy n V (fun k=>B (.inl k)) i) (by norm_num))
      | inr i=>
        exact (norm_sq_le_potential hB).trans (mul_le_mul_of_nonneg_left
          (second_coordinate_energy n V B i) (by norm_num))
    | succ j=>
      intro V B i hB
      cases i with
      | inl i=>exact ih V (olderL n (j+1) B) i hB
      | inr i=>simp [activeProjection,activeEnergy,insertOld]

lemma continuous_rootedChart (n : ℕ) (V : Field n) : Continuous (rootedChart n V):=
  (continuous_rootedSection n V).comp (continuous_pi (fun i=>continuous_expChart.comp (continuous_apply i)))

lemma continuous_activeEnergy (n : ℕ) : ∀j (V : Field n) (i : NoiseIndex n j),
    Continuous (fun B=>activeEnergy n j V B i):=by
  intro j
  induction j with
  | zero=>
    intro V i
    simpa only [activeEnergy,Function.comp_def,HistoryTangent,NoiseIndex] using
      (continuous_oneStepEnergy (rootLink n i)).comp
        (continuous_const.prodMk (continuous_rootedChart n V))
  | succ j ih=>
    cases j with
    | zero=>
      intro V i
      have hP : Continuous (fun B : HistoryTangent n 1=>rootedChart n V (fun k=>B (.inl k))):=
        (continuous_rootedChart n V).comp
          (continuous_pi (fun k : RootIndex n=>continuous_apply (Sum.inl k : NoiseIndex n 1)))
      have hU : Continuous (fun B : HistoryTangent n 1=>
          rootedChart (doubleIndex n) (referenceLift V) (fun k=>B (.inr k))):=
        (continuous_rootedChart (doubleIndex n) (referenceLift V)).comp
          (continuous_pi (fun k : RootIndex (doubleIndex n)=>continuous_apply (Sum.inr k : NoiseIndex n 1)))
      cases i with
      | inl i=>simpa only [activeEnergy,Function.comp_def] using
          (continuous_oneStepEnergy (rootLink n i)).comp (continuous_const.prodMk hP)
      | inr i=>
        simpa only [activeEnergy,Function.comp_def,Pi.add_apply,Pi.add_def] using
          ((continuous_oneStepEnergy (rootLink (doubleIndex n) i)).comp (hP.prodMk hU)).const_mul 2 |>.add
            (((continuous_oneStepEnergy (coarseLink (rootLink (doubleIndex n) i))).comp
              (continuous_const.prodMk hP)).const_mul 2)
    | succ j=>
      intro V i
      cases i with
      | inl i=>simpa only [activeEnergy,Function.comp_def] using
          (ih V i).comp (olderL n (j+1)).continuous
      | inr i=>exact continuous_const

def profileLoad (n j : ℕ) (S : Finset (NoiseIndex n j)) (A : S→Vector)
    (i : NoiseIndex n j) : ℝ:=
  ∑f : FactorIndex n j,if i∈factorSupport n j f then
    ‖mask (factorSupport n j f) (joinSelectedLinear S (A,0))‖^2 else 0

lemma profileLoad_nonneg (n j : ℕ) (S : Finset (NoiseIndex n j)) (A : S→Vector)
    (i : NoiseIndex n j) : 0≤profileLoad n j S A i:=by
  unfold profileLoad
  exact sum_nonneg (fun f _=>by split_ifs <;> positivity)

lemma profileLoad_pairing (n j : ℕ) (S : Finset (NoiseIndex n j)) (A : S→Vector)
    (v : NoiseIndex n j→ℝ) :
    (∑i,profileLoad n j S A i*v i)=
      ∑f : FactorIndex n j,‖mask (factorSupport n j f) (joinSelectedLinear S (A,0))‖^2*
        ∑i∈factorSupport n j f,v i:=by
  unfold profileLoad
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro f _
  rw [mul_sum]
  simp only [ite_mul,zero_mul]
  rw [←sum_filter]
  congr 1
  ext i
  simp

lemma profileLoad_zero_off_collar (n j : ℕ) (S : Finset (NoiseIndex n j)) (A : S→Vector)
    (i : NoiseIndex n j) (hi : i∉collar n j S) : profileLoad n j S A i=0:=by
  unfold profileLoad
  apply sum_eq_zero
  intro f _
  split_ifs with hf
  · have ht : f∉touching n j S:=fun h=>hi (factor_subset_collar n j S f h hf)
    rw [masked_selectedDirection_zero n j S A f ht,norm_zero,zero_pow (by decide)]
  · rfl

def physicalProfile (n j : ℕ) (V : Field n) (S : Finset (NoiseIndex n j)) (A : S→Vector)
    (B : Complement n j S→Vector) : ℝ:=
  ∑i,profileLoad n j S A i*activeEnergy n j V (complementL S B) i

lemma physicalProfile_nonneg (n j : ℕ) (V : Field n) (S : Finset (NoiseIndex n j))
    (A : S→Vector) (B : Complement n j S→Vector) : 0≤physicalProfile n j V S A B:=
  sum_nonneg (fun i _=>mul_nonneg (profileLoad_nonneg n j S A i) (activeEnergy_nonneg n j V _ i))

lemma continuous_physicalProfile (n j : ℕ) (V : Field n) (S : Finset (NoiseIndex n j))
    (A : S→Vector) : Continuous (physicalProfile n j V S A):=by
  apply continuous_finsetSum
  intro i _
  exact continuous_const.mul ((continuous_activeEnergy n j V i).comp (complementL S).continuous)

theorem selectedProfile_le_physical (n j : ℕ) (V : Field n)
    (S : Finset (NoiseIndex n j)) (A : S→Vector) (B : Complement n j S→Vector)
    (hB : ∀i,‖complementL S B i‖≤Real.pi) :
    selectedProfile n j S A B≤8*physicalProfile n j V S A B:=by
  let D:=joinSelectedLinear S (A,0)
  let X:=complementL S B
  have hf (f : FactorIndex n j) :
      ‖mask (factorSupport n j f) (activeProjection n j X)‖^2≤
        8*∑i∈factorSupport n j f,activeEnergy n j V X i:=by
    apply (mask_square _ _).trans
    have hh:=sum_le_sum (s:=factorSupport n j f) (fun i _=>active_norm_sq_le_energy n j V X i (hB i))
    simpa only [←mul_sum] using hh
  have hh:=sum_le_sum (s:=(univ : Finset (FactorIndex n j))) (fun f _=>
    mul_le_mul_of_nonneg_left (hf f) (sq_nonneg ‖mask (factorSupport n j f) D‖))
  have he:=profileLoad_pairing n j S A (activeEnergy n j V X)
  change (∑f : FactorIndex n j,‖mask (factorSupport n j f) D‖^2*
      ‖mask (factorSupport n j f) (activeProjection n j X)‖^2)≤_
  apply hh.trans_eq
  dsimp only [physicalProfile,D,X] at *
  rw [he,mul_sum]
  apply sum_congr rfl
  intro f _
  ring

lemma physicalProfile_integrable (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j))
    (A : S→Vector) : Integrable (physicalProfile n j 1 S A)
      (freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0):=
  WilsonHaarCorrectionMoments.integrable_continuous (fiberRawCost n j β α S) _
    (continuous_physicalProfile n j 1 S A)

theorem mean_selectedProfile_le_physical (n j : ℕ) (β α : ℝ)
    (S : Finset (NoiseIndex n j)) (A : S→Vector) :
    (∫B,selectedProfile n j S A B ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0)≤
      8*(∫B,physicalProfile n j 1 S A B ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0):=by
  let H:=fiberRawCost n j β α S
  have hp:=law_root_bound H
  have hh : ∀ᵐB ∂law H,selectedProfile n j S A B≤8*physicalProfile n j 1 S A B:=by
    filter_upwards [hp] with B hB
    apply selectedProfile_le_physical n j 1 S A B
    intro i
    rw [complementL_apply]
    split_ifs with hi
    · simpa only [norm_zero] using Real.pi_pos.le
    · exact hB ⟨i,hi⟩
  have hi : Integrable (selectedProfile n j S A) (law H):=
    WilsonHaarCorrectionMoments.integrable_continuous H _ (continuous_selectedProfile n j S A)
  have hphys : Integrable (physicalProfile n j 1 S A) (law H):=physicalProfile_integrable n j β α S A
  have hm:=integral_mono_ae hi (hphys.const_mul 8) hh
  rwa [integral_const_mul] at hm

def IsActive (n : ℕ) : (j : ℕ)→NoiseIndex n j→Prop
  | 0,_=>True
  | 1,_=>True
  | j+2,.inl i=>IsActive n (j+1) i
  | _+2,.inr _=>False

lemma activeProjection_eq (n : ℕ) : ∀j (B : HistoryTangent n j) (i : NoiseIndex n j),
    IsActive n j i→activeProjection n j B i=B i:=by
  intro j
  induction j with
  | zero=>intro B i _;rfl
  | succ j ih=>
    cases j with
    | zero=>intro B i _;rfl
    | succ j=>
      intro B i hi
      cases i with
      | inl i=>exact ih (olderL n (j+1) B) i hi
      | inr i=>exact hi.elim

lemma coarsest_isActive (n : ℕ) : ∀j (k : RootIndex n),IsActive n j (coarsestIndex n j k):=by
  intro j
  induction j with
  | zero=>intro k;trivial
  | succ j ih=>
    cases j with
    | zero=>intro k;trivial
    | succ j=>exact ih

lemma coarsest_not_finest (n j : ℕ) (k : RootIndex n)
    (e : Link 4 (scaleIndex n (j+2))) :
    coarsestIndex n (j+1) k∉finestSupport n (j+1) e:=by
  exact fun h=>(finestSupport_mem_inl n j (coarsestIndex n j k) e).mp h

lemma kernel_support_active (n : ℕ) : ∀j (f : KernelIndex n j) (k : RootIndex n),
    coarsestIndex n j k∈kernelSupport n j f→
      ∀i∈kernelSupport n j f,IsActive n j i:=by
  intro j
  induction j with
  | zero=>intro f k _ i _;trivial
  | succ j ih=>
    cases j with
    | zero=>intro f k _ i _;trivial
    | succ j=>
      intro f k hk i hi
      cases f with
      | inl f=>
        have hk':=(kernelSupport_mem_ll n (j+1) (coarsestIndex n (j+1) k) f).mp hk
        cases i with
        | inl i=>exact ih f k hk' i ((kernelSupport_mem_ll n (j+1) i f).mp hi)
        | inr i=>exact ((kernelSupport_mem_rl n (j+1) i f).mp hi).elim
      | inr l=>
        exact (coarsest_not_finest n j k l
          ((kernelSupport_mem_lr n (j+1) (coarsestIndex n (j+1) k) l).mp hk)).elim

lemma factor_support_active (n j : ℕ) (f : FactorIndex n j) (k : RootIndex n)
    (hk : coarsestIndex n j k∈factorSupport n j f) :
    ∀i∈factorSupport n j f,IsActive n j i:=by
  cases f with
  | inr f=>exact kernel_support_active n j f k hk
  | inl p=>
    cases j with
    | zero=>intro i _;trivial
    | succ j=>
      obtain ⟨e,_he,hi⟩:=mem_biUnion.mp hk
      exact (coarsest_not_finest n j k e hi).elim

lemma touching_support_active (n j : ℕ) (S : Finset (NoiseIndex n j)) (hS : IsCurrent S)
    (f : FactorIndex n j) (hf : f∈touching n j S) :
    ∀i∈factorSupport n j f,IsActive n j i:=by
  obtain ⟨k,hk⟩:=(mem_filter.mp hf).2
  obtain ⟨q,hq⟩:=hS k (mem_inter.mp hk).2
  apply factor_support_active n j f q
  rw [hq]
  exact (mem_inter.mp hk).1

def factorSource (n j : ℕ) (V : Field n) (S : Finset (NoiseIndex n j))
    (f : FactorIndex n j) (B : Complement n j S→Vector) : ℝ:=
  ∑i∈factorSupport n j f,activeEnergy n j V (complementL S B) i

lemma factorSource_nonneg (n j : ℕ) (V : Field n) (S : Finset (NoiseIndex n j))
    (f : FactorIndex n j) (B : Complement n j S→Vector) : 0≤factorSource n j V S f B:=
  sum_nonneg (fun i _=>activeEnergy_nonneg n j V _ i)

lemma continuous_factorSource (n j : ℕ) (V : Field n) (S : Finset (NoiseIndex n j))
    (f : FactorIndex n j) : Continuous (factorSource n j V S f):=by
  apply continuous_finsetSum
  intro i _
  exact (continuous_activeEnergy n j V i).comp (complementL S).continuous

theorem bad_factor_source_lower (n j : ℕ) (V : Field n)
    (S : Finset (NoiseIndex n j)) (hS : IsCurrent S)
    (f : FactorIndex n j) (hf : f∈touching n j S) {r : ℝ} (hr : 0≤r)
    (B : Complement n j S→Vector) (hB : ∀i,‖complementL S B i‖≤Real.pi)
    (hbad : f∉WilsonCurrentHessianRemainder.regularFactors n j r (complementL S B)) :
    r^2<8*factorSource n j V S f B:=by
  have hn : ¬∀i∈factorSupport n j f,‖complementL S B i‖≤r:=by
    simpa only [WilsonCurrentHessianRemainder.regularFactors,mem_filter,Finset.mem_univ,true_and] using hbad
  push Not at hn
  obtain ⟨i,hi,hri⟩:=hn
  have hs : r^2<‖complementL S B i‖^2:=by
    exact (sq_lt_sq₀ hr (norm_nonneg _)).mpr hri
  have ha:=active_norm_sq_le_energy n j V (complementL S B) i (hB i)
  rw [activeProjection_eq n j _ i (touching_support_active n j S hS f hf i hi)] at ha
  have he : activeEnergy n j V (complementL S B) i≤factorSource n j V S f B:=
    single_le_sum (fun k _=>activeEnergy_nonneg n j V _ k) hi
  linarith only [hs,ha,he]

def sourceProfile (n j : ℕ) (V : Field n) (S : Finset (NoiseIndex n j)) (A : S→Vector)
    (t : ℝ) (B : Complement n j S→Vector) : ℝ:=
  ∑f : FactorIndex n j,‖mask (factorSupport n j f) (joinSelectedLinear S (A,0))‖^2*
    Real.exp (t*factorSource n j V S f B)

lemma sourceProfile_nonneg (n j : ℕ) (V : Field n) (S : Finset (NoiseIndex n j))
    (A : S→Vector) (t : ℝ) (B : Complement n j S→Vector) : 0≤sourceProfile n j V S A t B:=
  sum_nonneg (fun _f _=>mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)

lemma continuous_sourceProfile (n j : ℕ) (V : Field n) (S : Finset (NoiseIndex n j))
    (A : S→Vector) (t : ℝ) : Continuous (sourceProfile n j V S A t):=by
  apply continuous_finsetSum
  intro f _
  exact continuous_const.mul ((continuous_const.mul (continuous_factorSource n j V S f)).rexp)

theorem badProfile_le_source (n j : ℕ) (V : Field n)
    (S : Finset (NoiseIndex n j)) (hS : IsCurrent S) (A : S→Vector)
    {r t : ℝ} (hr : 0≤r) (ht : 0<t) (B : Complement n j S→Vector)
    (hB : ∀i,‖complementL S B i‖≤Real.pi) :
    WilsonCurrentHessianRemainder.badProfile n j S A r B≤
      (16/t)*Real.exp (-t*r^2/16)*sourceProfile n j V S A t B:=by
  let X:=complementL S B
  let D:=joinSelectedLinear S (A,0)
  let K:=(16/t)*Real.exp (-t*r^2/16)
  have hK : 0≤K:=by dsimp [K];positivity
  have hf (f : FactorIndex n j)
      (hf : f∈(univ : Finset (FactorIndex n j)) \ WilsonCurrentHessianRemainder.regularFactors n j r X) :
      ‖mask (factorSupport n j f) D‖^2*‖mask (factorSupport n j f) (activeProjection n j X)‖^2≤
        K*(‖mask (factorSupport n j f) D‖^2*Real.exp (t*factorSource n j V S f B)):=by
    by_cases htouch : f∈touching n j S
    · have hlow:=bad_factor_source_lower n j V S hS f htouch hr B hB (mem_sdiff.mp hf).2
      have htail:=Mettapedia.Analysis.ExponentialMoments.le_exponential_source_above
        ht (show r^2/8≤factorSource n j V S f B by linarith only [hlow])
      have hmask : ‖mask (factorSupport n j f) (activeProjection n j X)‖^2≤
          8*factorSource n j V S f B:=by
        apply (mask_square _ _).trans
        have he:=sum_le_sum (s:=factorSupport n j f)
          (fun i _=>active_norm_sq_le_energy n j V X i (hB i))
        simpa only [factorSource,←mul_sum] using he
      have he : -(t*(r^2/8))/2= -t*r^2/16:=by ring
      rw [he] at htail
      have hbound:=mul_le_mul_of_nonneg_left htail (by norm_num : (0:ℝ)≤8)
      have hbound' : ‖mask (factorSupport n j f) (activeProjection n j X)‖^2≤
          K*Real.exp (t*factorSource n j V S f B):=hmask.trans (hbound.trans_eq (by dsimp [K];ring))
      exact (mul_le_mul_of_nonneg_left hbound' (sq_nonneg _)).trans_eq (by ring)
    · simp only [D,masked_selectedDirection_zero n j S A f htouch,norm_zero,
        zero_pow (by decide : (2:ℕ)≠0),zero_mul,mul_zero,le_refl]
  have hh:=sum_le_sum hf
  change (∑f∈(univ : Finset (FactorIndex n j)) \ WilsonCurrentHessianRemainder.regularFactors n j r X,
    ‖mask (factorSupport n j f) D‖^2*‖mask (factorSupport n j f) (activeProjection n j X)‖^2)≤_
  apply hh.trans
  rw [←mul_sum]
  apply mul_le_mul_of_nonneg_left _ hK
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun f _ _=>
    mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)

def factorSourceRatio (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j))
    (f : FactorIndex n j) (t : ℝ) : ℝ:=
  ∫B,Real.exp (t*factorSource n j 1 S f B)
    ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0

lemma factorSourceRatio_eq_partition (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j))
    (f : FactorIndex n j) (t : ℝ) :
    factorSourceRatio n j β α S f t=
      (∫B,Real.exp (-(fiberRawCost n j β α S B))*Real.exp (t*factorSource n j 1 S f B)
        ∂Measure.pi (fun _ : Complement n j S=>logHaar))/
      (∫B,Real.exp (-(fiberRawCost n j β α S B))
        ∂Measure.pi (fun _ : Complement n j S=>logHaar)):=by
  change (∫B,Real.exp (t*factorSource n j 1 S f B) ∂law (fiberRawCost n j β α S))=_
  rw [law,integral_tilted_neg]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ (fun B=>mul_comm _ _)

lemma integral_sourceProfile (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j))
    (A : S→Vector) (t : ℝ) :
    (∫B,sourceProfile n j 1 S A t B ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0)=
      ∑f : FactorIndex n j,‖mask (factorSupport n j f) (joinSelectedLinear S (A,0))‖^2*
        factorSourceRatio n j β α S f t:=by
  unfold sourceProfile factorSourceRatio
  have hi (f : FactorIndex n j) : Integrable
      (fun B : Complement n j S→Vector=>‖mask (factorSupport n j f) (joinSelectedLinear S (A,0))‖^2*
        Real.exp (t*factorSource n j 1 S f B)) (freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0):=
    WilsonHaarCorrectionMoments.integrable_continuous (fiberRawCost n j β α S) _
      (continuous_const.mul ((continuous_const.mul (continuous_factorSource n j 1 S f)).rexp))
  rw [integral_finsetSum univ (fun f _=>hi f)]
  simp only [integral_const_mul]

theorem mean_badProfile_source (n j : ℕ) (β α : ℝ)
    (S : Finset (NoiseIndex n j)) (hS : IsCurrent S) (A : S→Vector)
    {r t : ℝ} (hr : 0≤r) (ht : 0<t) :
    (∫B,WilsonCurrentHessianRemainder.badProfile n j S A r B
      ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0)≤
      (16/t)*Real.exp (-t*r^2/16)*
        ∑f : FactorIndex n j,‖mask (factorSupport n j f) (joinSelectedLinear S (A,0))‖^2*
          factorSourceRatio n j β α S f t:=by
  let H:=fiberRawCost n j β α S
  have hp:=law_root_bound H
  have hh : ∀ᵐB ∂law H,WilsonCurrentHessianRemainder.badProfile n j S A r B≤
      ((16/t)*Real.exp (-t*r^2/16))*sourceProfile n j 1 S A t B:=by
    filter_upwards [hp] with B hB
    apply badProfile_le_source n j 1 S hS A hr ht B
    intro i
    rw [complementL_apply]
    split_ifs with hi
    · simpa only [norm_zero] using Real.pi_pos.le
    · exact hB ⟨i,hi⟩
  have hs : Integrable (sourceProfile n j 1 S A t) (law H):=
    WilsonHaarCorrectionMoments.integrable_continuous H _ (continuous_sourceProfile n j 1 S A t)
  have hb : Integrable (WilsonCurrentHessianRemainder.badProfile n j S A r) (law H):=
    WilsonCurrentHessianRemainder.badProfile_integrable n j β α r S A
  have hm:=integral_mono_ae hb (hs.const_mul _) hh
  rw [integral_const_mul] at hm
  have he:=integral_sourceProfile n j β α S A t
  change _≤((16/t)*Real.exp (-t*r^2/16))*(∫B,sourceProfile n j 1 S A t B ∂law H) at hm
  rw [show (∫B,sourceProfile n j 1 S A t B ∂law H)=_ from he] at hm
  exact hm

theorem weighted_source_ratios_le (n j : ℕ) (β α t h : ℝ)
    (S : Finset (NoiseIndex n j))
    (hsource : ∀f∈touching n j S,factorSourceRatio n j β α S f t≤Real.exp h)
    (A : S→Vector) :
    (∑f : FactorIndex n j,‖mask (factorSupport n j f) (joinSelectedLinear S (A,0))‖^2*
      factorSourceRatio n j β α S f t)≤67*Real.exp h*mass A:=by
  have hf (f : FactorIndex n j) :
      ‖mask (factorSupport n j f) (joinSelectedLinear S (A,0))‖^2*
        factorSourceRatio n j β α S f t≤
      ‖mask (factorSupport n j f) (joinSelectedLinear S (A,0))‖^2*Real.exp h:=by
    by_cases ht : f∈touching n j S
    · exact mul_le_mul_of_nonneg_left (hsource f ht) (sq_nonneg _)
    · simp only [masked_selectedDirection_zero n j S A f ht,norm_zero,
        zero_pow (by decide : (2:ℕ)≠0),zero_mul,le_refl]
  have hh:=sum_le_sum (s:=univ) (fun f _=>hf f)
  rw [←sum_mul] at hh
  have hm:=mul_le_mul_of_nonneg_right (sum_mask_square n j (joinSelectedLinear S (A,0)))
    (Real.exp_pos h).le
  rw [selectedDirection_mass] at hm
  exact hh.trans (hm.trans_eq (by ring))

theorem mean_badProfile_of_sources {ρ β α h r : ℝ} (hρ : 0<ρ) (hβ : 0<β)
    (hr : 0≤r) (n j : ℕ) (S : Finset (NoiseIndex n j)) (hS : IsCurrent S)
    (hsource : ∀f∈touching n j S,factorSourceRatio n j β α S f (ρ*β)≤Real.exp h)
    (A : S→Vector) :
    β*(∫B,WilsonCurrentHessianRemainder.badProfile n j S A r B
      ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0)≤
      (1072/ρ)*Real.exp (h-ρ*β*r^2/16)*mass A:=by
  have hm:=mean_badProfile_source n j β α S hS A hr (mul_pos hρ hβ)
  have hs:=weighted_source_ratios_le n j β α (ρ*β) h S hsource A
  have hb:=mul_le_mul_of_nonneg_left hs
    (by positivity : 0≤(16/(ρ*β))*Real.exp (-(ρ*β)*r^2/16))
  have hh:=mul_le_mul_of_nonneg_left (hm.trans hb) hβ.le
  apply hh.trans_eq
  rw [show h-ρ*β*r^2/16=h+(-(ρ*β)*r^2/16) by ring,Real.exp_add]
  field_simp
  ring

theorem mean_badProfile_thermal_of_sources {ρ β α h b p : ℝ}
    (hρ : 0<ρ) (hb : 0<b) (hp : 0≤p) (hbβ : b≤β)
    (n j : ℕ) (S : Finset (NoiseIndex n j)) (hS : IsCurrent S)
    (hsource : ∀f∈touching n j S,factorSourceRatio n j β α S f (ρ*β)≤Real.exp h)
    (A : S→Vector) :
    β*(∫B,WilsonCurrentHessianRemainder.badProfile n j S A (p/Real.sqrt b) B
      ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0)≤
      (1072/ρ)*Real.exp (h-ρ*p^2/16)*mass A:=by
  have hβ : 0<β:=hb.trans_le hbβ
  have hm:=mean_badProfile_of_sources hρ hβ (div_nonneg hp (Real.sqrt_nonneg b)) n j S hS hsource A
  apply hm.trans
  have he : (p/Real.sqrt b)^2=p^2/b:=by rw [div_pow,Real.sq_sqrt hb.le]
  have hlow : p^2≤β*(p/Real.sqrt b)^2:=by
    rw [he]
    have hh:=mul_le_mul_of_nonneg_right hbβ (div_nonneg (sq_nonneg p) hb.le)
    have he' : b*(p^2/b)=p^2:=by field_simp
    rwa [he'] at hh
  have hexp : Real.exp (h-ρ*β*(p/Real.sqrt b)^2/16)≤Real.exp (h-ρ*p^2/16):=by
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left hlow hρ.le]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by positivity : 0≤1072/ρ))
    (by unfold mass;exact sum_nonneg (fun i _=>sq_nonneg _))

theorem current_joint_thermal_source {α β b p ρ h : ℝ}
    (hα : 4≤α) (hα8 : α≤8) (hβ : 1≤β) (hb : 0<b) (hp : 0≤p)
    (hfloor : (66*p)^2≤b) (hwindow : β≤2*b) (hbβ : b≤β) (hρ : 0<ρ)
    (n j : ℕ) (S : Finset (NoiseIndex n j)) (hS : IsCurrent S)
    (hsource : ∀f∈touching n j S,factorSourceRatio n j β α S f (ρ*β)≤Real.exp h)
    (A : S→Vector)
    (C : Fin 3→(Complement n j S→Vector)→L[ℝ] (Complement n j S→ℝ))
    (hsolve : ∀k B c,regularizedForm (fiberRawCost n j β α S)
      (axisField k (C k B)) (axisField k c)=
        -(1/2:ℝ)*fderiv ℝ (fderiv ℝ (compensatedScore n j β α S A 0)) 0 B (axisField k c))
    (hzero : ∀k b,C k (axisField k b)=0) :
    (∫B,(quadraticCorrection (fiberRawCost n j β α S) C B)^2
      ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0)≤
      (WilsonCurrentHessianRemainder.thermalMomentBudget p+
        (9648/ρ)*WilsonCurrentHessianRemainder.momentBudget (2*p^2)*Real.exp (h-ρ*p^2/16))*mass A+
      3*(∑c : Fin 3,∫B,WilsonCurrentHessianRemainder.badCorrectionEnergy n j β α S C (p/Real.sqrt b) c B
        ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0):=by
  have hU:=WilsonCurrentHessianRemainder.current_joint_thermal_moment
    hα hα8 hβ hb hp hfloor hwindow n j S hS A C hsolve hzero
  have hB:=mean_badProfile_thermal_of_sources hρ hb hp hbβ n j S hS hsource A
  have hm:=mul_le_mul_of_nonneg_left hB
    (mul_nonneg (by norm_num : (0:ℝ)≤9)
      (WilsonCurrentHessianRemainder.momentBudget_nonneg (by positivity : 0≤2*p^2)))
  rw [show (9648:ℝ)/ρ=9*(1072/ρ) by ring]
  nlinarith only [hU,hm]

lemma oneStepEnergy_support_bound {n : ℕ} (V : Field n) (U : Field (doubleIndex n))
    (e : Link 4 (doubleIndex n)) :
    oneStepEnergy V U e≤
      1664*(∑p∈curvatureSupport {e},potential (holonomy (fun i=>U (linkAt p i))))+
        4*softGap V U (coarseLink e):=by
  have he : curvatureSupport {e}=linkNeighborhood e∪meanCurvatureNeighborhood (coarseLink e):=by
    simp [curvatureSupport]
  have ha : (∑p∈linkNeighborhood e,potential (holonomy (fun i=>U (linkAt p i))))≤
      ∑p∈curvatureSupport {e},potential (holonomy (fun i=>U (linkAt p i))):=by
    apply sum_le_sum_of_subset_of_nonneg
      (by rw [he];exact Finset.subset_union_left)
      (fun p _ _=>(potential_bounds _).1)
  have hb : (∑p∈meanCurvatureNeighborhood (coarseLink e),potential (holonomy (fun i=>U (linkAt p i))))≤
      ∑p∈curvatureSupport {e},potential (holonomy (fun i=>U (linkAt p i))):=by
    apply sum_le_sum_of_subset_of_nonneg
      (by rw [he];exact Finset.subset_union_right)
      (fun p _ _=>(potential_bounds _).1)
  unfold oneStepEnergy
  linarith only [ha,hb]

lemma oneStepEnergy_support_card {n : ℕ} (e : Link 4 (doubleIndex n)) :
    (curvatureSupport {e}).card≤264:=by
  simpa using curvatureSupport_card_le ({e}:Finset (Link 4 (doubleIndex n)))

lemma referenceLift_root_aux (n : ℕ) (V : Field n) (l : Link 4 n) :
    referenceLift V (rootLink n (.inl l))=V l:=by
  have he : rootLink n (.inl l)=blockEdge l 1:=rfl
  have h:=congrFun (blockField_referenceLift V) l
  change referenceLift V (blockEdge l 0)*referenceLift V (blockEdge l 1)=V l at h
  rw [referenceLift_tree V _ (isTree_first l),one_mul] at h
  rwa [he]

lemma constantField_flat (n : ℕ) (q : SU2) :
    SU2WilsonAssembly.ScaleTwo.totalAction n (fun _=>q)=0:=by
  have hh : holonomy (fun _i : Fin 4=>q)=1:=by unfold holonomy;group
  simp only [SU2WilsonAssembly.ScaleTwo.totalAction_apply,hh,
    (potential_zero_iff (1:SU2)).mpr rfl,sum_const_zero]

theorem flat_fine_nonzero_root (n : ℕ) :
    ∃U : Field (doubleIndex n),
      SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U=0 ∧
      noiseEnergy (1 : Field n) U (rootLink n (.inl (0,0)))=1 ∧
      ‖logChart (noise (1 : Field n) U (rootLink n (.inl (0,0))))‖=Real.pi/2 ∧
      softGap (1 : Field n) U (0,0)=1:=by
  let q:=WilsonCycleResponse.axisGroup 0
  let P : Field n:=fun _=>q
  let U:=referenceLift P
  have hscalar : Thermal.scalar q=0:=by
    change Thermal.scalar (WilsonCycleResponse.axisGroup 0)=0
    rw [scalar_eq_quaternion_re,WilsonCycleResponse.quaternion_axisGroup,
      WilsonCycleResponse.axisQuaternion_re]
  have hpot : potential q=1:=by rw [Thermal.potential_eq,hscalar];norm_num
  have hnoise : noise (1 : Field n) U (rootLink n (.inl (0,0)))=q:=by
    unfold noise U
    rw [gaugeFix_referenceLift,referenceLift_one]
    simp only [Pi.one_apply,inv_one,mul_one]
    exact referenceLift_root_aux n P (0,0)
  have hflat : SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U=0:=by
    rw [SU2WilsonAssembly.ScaleTwo.totalAction_referenceLift,constantField_flat,mul_zero]
  refine ⟨U,hflat,?_,?_,?_⟩
  · exact (congrArg (SU2WilsonBlockIntegration.potential : SU2→ℝ) hnoise).trans hpot
  · rw [hnoise,norm_logChart q (by rw [hscalar];norm_num),hscalar,Real.arccos_zero]
  · have hm:=mean_referenceLift P (0,0)
    change mean U (0,0)=quaternion q at hm
    unfold softGap
    rw [hm,norm_quaternion,pairing_quaternion]
    simp only [Pi.one_apply,inv_one,mul_one,hpot]
    norm_num

theorem no_curvature_only_root_domination (n : ℕ) :
    ¬∃C : ℝ,∀ (U : Field (doubleIndex n)) (e : Link 4 (doubleIndex n)),
      noiseEnergy (1 : Field n) U e≤C*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U:=by
  rintro ⟨C,hC⟩
  obtain ⟨U,hflat,hroot,_hlog,_hkernel⟩:=flat_fine_nonzero_root n
  have h:=hC U (rootLink n (.inl (0,0)))
  rw [hflat,hroot,mul_zero] at h
  norm_num at h

lemma finestSupport_origin (n j : ℕ) (e : Link 4 (scaleIndex n (j+1)))
    (i : NoiseIndex n j) (hi : i∈finestSupport n j e) :
    origin n j i=projectLink n (j+1) e:=by
  cases j with
  | zero=>
    have he:=(mem_rootSupport n e i).mp hi
    change projectLink n 1 (freeEdge n i)=_
    rw [←WilsonConditionalCenter.rootLink_eq_freeEdge,he]
  | succ j=>
    cases i with
    | inl i=>exact ((finestSupport_mem_inl n j i e).mp hi).elim
    | inr i=>
      have he:=(finestSupport_mem_inr n j i e).mp hi
      change projectLink n (j+2) (freeEdge (scaleIndex n (j+1)) i)=_
      rw [←WilsonConditionalCenter.rootLink_eq_freeEdge,he]

lemma meanSupport_projected_distance (n j : ℕ) (l : Link 4 (scaleIndex n j))
    (i : RootIndex (scaleIndex n j)) (hi : i∈meanSupport (scaleIndex n j) l) :
    dist (projectLink n (j+1) (freeEdge (scaleIndex n j) i)) (projectLink n j l)≤2:=by
  have he:=(meanSupport_iff (scaleIndex n j) l i).mp hi
  obtain ⟨ε,_hε,hε⟩:=mem_biUnion.mp he
  rcases (show rootLink (scaleIndex n j) i=(MaxwellAveragedBlock.cellPoint l.1 ε,l.2) ∨
    rootLink (scaleIndex n j) i=(MaxwellAveragedBlock.cellPoint l.1 ε+step l.2,l.2) by
      simpa only [Finset.mem_insert,Finset.mem_singleton] using hε) with h|h
  · rw [←WilsonConditionalCenter.rootLink_eq_freeEdge,h]
    exact (cell_project_dist n j l ε).trans (by norm_num)
  · rw [←WilsonConditionalCenter.rootLink_eq_freeEdge,h]
    exact cell_next_project_dist n j l ε

def kernelAnchor (n : ℕ) : (j : ℕ)→KernelIndex n j→Link 4 n
  | 0,l=>l
  | j+1,.inl f=>kernelAnchor n j f
  | j+1,.inr l=>projectLink n (j+1) l

lemma kernelSupport_anchor_distance (n : ℕ) : ∀j (f : KernelIndex n j)
    (i : NoiseIndex n j),i∈kernelSupport n j f→dist (origin n j i) (kernelAnchor n j f)≤2:=by
  intro j
  induction j with
  | zero=>
    intro f i hi
    exact meanSupport_projected_distance n 0 f i hi
  | succ j ih=>
    intro f i hi
    cases f with
    | inl f=>
      cases i with
      | inl i=>exact ih f i ((kernelSupport_mem_ll n j i f).mp hi)
      | inr i=>exact ((kernelSupport_mem_rl n j i f).mp hi).elim
    | inr l=>
      cases i with
      | inl i=>
        have he:=finestSupport_origin n j l i ((kernelSupport_mem_lr n j i l).mp hi)
        change dist (origin n j i) (projectLink n (j+1) l)≤2
        rw [he,dist_self];norm_num
      | inr i=>exact meanSupport_projected_distance n (j+1) l i ((kernelSupport_mem_rr n j i l).mp hi)

def factorAnchor (n j : ℕ) : FactorIndex n j→Link 4 n
  | .inl p=>projectLink n (j+1) (p.1,0)
  | .inr f=>kernelAnchor n j f

lemma factorSupport_anchor_distance (n j : ℕ) (f : FactorIndex n j)
    (i : NoiseIndex n j) (hi : i∈factorSupport n j f) :
    dist (origin n j i) (factorAnchor n j f)≤2:=by
  cases f with
  | inr f=>exact kernelSupport_anchor_distance n j f i hi
  | inl p=>
    obtain ⟨e,he,hi⟩:=mem_biUnion.mp hi
    rw [finestSupport_origin n j e i hi]
    have hd:=WilsonKineticLocality.support_distance_le_one p e he
    exact ((projectLink_dist_le n (j+1) e (p.1,0)).trans hd).trans (by norm_num)

lemma factorSupport_distance (n j : ℕ) (f : FactorIndex n j)
    (i k : NoiseIndex n j) (hi : i∈factorSupport n j f) (hk : k∈factorSupport n j f) :
    dist (origin n j i) (origin n j k)≤4:=by
  have h1:=factorSupport_anchor_distance n j f i hi
  have h2:=factorSupport_anchor_distance n j f k hk
  have h3:=dist_triangle (origin n j i) (factorAnchor n j f) (origin n j k)
  rw [dist_comm (factorAnchor n j f)] at h3
  linarith only [h1,h2,h3]

theorem profileLoad_zero_far (n j : ℕ) (S : Finset (NoiseIndex n j)) (A : S→Vector)
    (i : NoiseIndex n j) (hfar : ∀k∈S,4<dist (origin n j i) (origin n j k)) :
    profileLoad n j S A i=0:=by
  unfold profileLoad
  apply sum_eq_zero
  intro f _
  split_ifs with hi
  · have ht : f∉touching n j S:=by
      intro ht
      obtain ⟨k,hk⟩:=(mem_filter.mp ht).2
      exact (hfar k (mem_inter.mp hk).2).not_ge
        (factorSupport_distance n j f i k hi (mem_inter.mp hk).1)
    rw [masked_selectedDirection_zero n j S A f ht,norm_zero,zero_pow (by decide)]
  · rfl

lemma selectedDirection_weighted (n j : ℕ) (S : Finset (NoiseIndex n j)) (A : S→Vector)
    (w : NoiseIndex n j→ℝ) :
    (∑i,w i*‖joinSelectedLinear S (A,0) i‖^2)=∑i : S,w i.val*‖A i‖^2:=by
  let D:=joinSelectedLinear S (A,0)
  have hz : (∑i∈S,w i*‖D i‖^2)=∑i : NoiseIndex n j,w i*‖D i‖^2:=by
    apply sum_subset (subset_univ _)
    intro i _ hi
    dsimp [D]
    rw [selectedDirection_apply,dite_eq_right hi,norm_zero,zero_pow (by decide : (2:ℕ)≠0),mul_zero]
  change (∑i : NoiseIndex n j,w i*‖D i‖^2)=_
  rw [←hz,Finset.sum_subtype S (fun _=>Iff.rfl)]
  apply sum_congr rfl
  intro i _
  dsimp [D]
  rw [selectedDirection_apply,dite_eq_left i.property]

lemma factor_source_spatial (n j : ℕ) (S : Finset (NoiseIndex n j)) (A : S→Vector)
    {η : ℝ} (hη : 0≤η) (o : Link 4 n) (f : FactorIndex n j) :
    ‖mask (factorSupport n j f) (joinSelectedLinear S (A,0))‖^2*
      (∑i∈factorSupport n j f,Real.exp (η*dist o (origin n j i)))≤
    33*Real.exp (4*η)*(∑k∈factorSupport n j f,
      Real.exp (η*dist o (origin n j k))*‖joinSelectedLinear S (A,0) k‖^2):=by
  let D:=joinSelectedLinear S (A,0)
  let T:=factorSupport n j f
  let R:=∑k∈T,Real.exp (η*dist o (origin n j k))*‖D k‖^2
  have hR : 0≤R:=sum_nonneg (fun k _=>mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  have hpair (i k : NoiseIndex n j) (hi : i∈T) (hk : k∈T) :
      Real.exp (η*dist o (origin n j i))≤
        Real.exp (4*η)*Real.exp (η*dist o (origin n j k)):=by
    have hp:=factorSupport_distance n j f k i hk hi
    have hd:=dist_triangle o (origin n j k) (origin n j i)
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hh:=mul_le_mul_of_nonneg_left (show dist o (origin n j i)≤dist o (origin n j k)+4 by linarith only [hp,hd]) hη
    nlinarith only [hh]
  have ht (i : NoiseIndex n j) (hi : i∈T) :
      ‖mask T D‖^2*Real.exp (η*dist o (origin n j i))≤Real.exp (4*η)*R:=by
    have hh:=mul_le_mul_of_nonneg_right (mask_square T D) (Real.exp_pos (η*dist o (origin n j i))).le
    apply hh.trans
    rw [sum_mul]
    dsimp only [R]
    rw [mul_sum]
    exact sum_le_sum (fun k hk=>
      (mul_le_mul_of_nonneg_left (hpair i k hi hk) (sq_nonneg ‖D k‖)).trans_eq (by ring))
  have hh:=sum_le_sum ht
  rw [←mul_sum,sum_const,nsmul_eq_mul] at hh
  have hc : (T.card:ℝ)≤33:=by exact_mod_cast card_factorSupport_le n j f
  exact hh.trans ((mul_le_mul_of_nonneg_right hc (mul_nonneg (Real.exp_pos _).le hR)).trans_eq (by ring))

theorem profileLoad_spatial {η : ℝ} (hη : 0≤η) (n j : ℕ) (o : Link 4 n)
    (S : Finset (NoiseIndex n j)) (A : S→Vector) :
    (∑i,profileLoad n j S A i*Real.exp (η*dist o (origin n j i)))≤
      2211*Real.exp (4*η)*(∑i : S,Real.exp (η*dist o (origin n j i.val))*‖A i‖^2):=by
  rw [profileLoad_pairing]
  have hh:=sum_le_sum (s:=(univ : Finset (FactorIndex n j)))
    (fun f _=>factor_source_spatial n j S A hη o f)
  rw [←mul_sum] at hh
  have hm:=mul_le_mul_of_nonneg_left
    (factor_support_sum_all n j
      (fun i=>Real.exp (η*dist o (origin n j i))*‖joinSelectedLinear S (A,0) i‖^2)
      (fun i=>mul_nonneg (Real.exp_pos _).le (sq_nonneg _)))
    (by positivity : 0≤33*Real.exp (4*η))
  rw [selectedDirection_weighted] at hm
  exact hh.trans (hm.trans_eq (by ring))

lemma profileLoad_mass (n j : ℕ) (S : Finset (NoiseIndex n j)) (A : S→Vector) :
    (∑i,profileLoad n j S A i)≤2211*mass A:=by
  simpa only [zero_mul,mul_zero,Real.exp_zero,mul_one,one_mul,mass] using
    profileLoad_spatial (by norm_num : (0:ℝ)≤0) n j (0,0) S A

end Mettapedia.QuantumTheory.YangMills.WilsonCurrentSourceGeometry
