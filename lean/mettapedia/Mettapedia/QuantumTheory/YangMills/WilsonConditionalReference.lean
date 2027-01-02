import Mettapedia.ProbabilityTheory.ExponentialTiltEntropy
import Mettapedia.QuantumTheory.YangMills.WilsonKineticCalibration
import Mettapedia.QuantumTheory.YangMills.WilsonKineticLocality
import Mettapedia.QuantumTheory.YangMills.WilsonConditionalSources
import Mettapedia.QuantumTheory.YangMills.WilsonConditionalThird
import Mettapedia.QuantumTheory.YangMills.WilsonKineticResponse

/-!
# Positive-reference responses in the actual rooted conditional coordinates

The ordered shortest connectors are evaluated on the actual nonlinear
rooted field. Their jet cost is polynomial in their length and is paid
by the same summable factor-kernel majorants as the rotation calculus.
Constants precede volume, reference depth, retained background and chart
point. This response dictionary alone is not a normalized source theorem
or preservation of a generated interaction. The actual inserted source
also has a volume-uniform affine-row Taylor estimate on a regular chart,
with its background value and contact error retained.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512
noncomputable section
open Finset Set
open scoped Classical Quaternion Topology ContDiff InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonConditionalReference
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonBlockPilot
open SU2WilsonCoordinates SU2WilsonAveragedBlock SU2WilsonAveragedRooted
open SU2WilsonAveragedPaths WilsonKineticReference SU2WilsonJets
open WilsonConditionalThird SU2WilsonBlockIntegration SU2WilsonAveragedSmallFieldVariance
open SU2WilsonAveragedRegional WilsonKineticLocality
open Mettapedia.ProbabilityTheory.LocalConvexity
local instance quaternionRealStarModule : StarModule ℝ ℍ where
  star_smul r q := by simpa only [star_trivial] using Quaternion.star_smul r q

private lemma root_link_jet (n : ℕ) (V : Field n) (B : Tangent n)
    (hB : ∀ i,‖B i‖ ≤ 1) (e : Link 4 (doubleIndex n)) :
    JetBoundAt (fun A : Tangent n => quaternion (rootedChart n V A e)) B 3 :=
  ⟨contDiff_quaternion_rootedChart n V e,rooted_link_jet_bound n V B hB e⟩

private lemma root_walk_jet (n : ℕ) (V : Field n) (B : Tangent n)
    (hB : ∀ i,‖B i‖ ≤ 1) (x : Site 4 (doubleIndex n)) (ds : List (Fin 4)) :
    JetBoundAt (fun A : Tangent n => quaternion (walk (rootedChart n V A) x ds)) B (3*(ds.length:ℝ)) := by
  induction ds generalizing x with
  | nil => simpa only [walk,quaternion_one,List.length_nil,Nat.cast_zero,mul_zero] using
      (jet_one (E := Tangent n) (x := B))
  | cons μ ds ih =>
    have hh := jet_mul (by norm_num : (0:ℝ) ≤ 3) (by positivity : (0:ℝ) ≤ 3*(ds.length:ℝ))
      (root_link_jet n V B hB (x,μ)) (ih (x+step μ))
    simpa only [walk,quaternion_mul,List.length_cons,Nat.cast_add,Nat.cast_one,mul_add,mul_one,add_comm] using hh

private lemma root_axis_jet (n : ℕ) (V : Field n) (B : Tangent n)
    (hB : ∀ i,‖B i‖ ≤ 1) (x : Site 4 (doubleIndex n)) (μ : Fin 4) (z : ℤ) :
    JetBoundAt (fun A : Tangent n => quaternion (axisTransport (rootedChart n V A) x μ z)) B
      (3*(z.natAbs:ℝ)) := by
  unfold axisTransport
  split_ifs
  · simpa only [SU2WilsonAveragedLinearization.quaternion_inv_star,List.length_replicate] using
      jet_star (root_walk_jet n V B hB (x+z • step μ) (List.replicate z.natAbs μ))
  · simpa only [List.length_replicate] using root_walk_jet n V B hB x (List.replicate z.natAbs μ)

private lemma root_connector_jet (n : ℕ) (V : Field n) (B : Tangent n)
    (hB : ∀ i,‖B i‖ ≤ 1) (x y : Site 4 (doubleIndex n)) :
    JetBoundAt (fun A : Tangent n => quaternion (WilsonKineticReference.connector (rootedChart n V A) x y)) B
      (3*(connectorLength x y:ℝ)) := by
  have h0 := root_axis_jet n V B hB (coordinatePoint x y 0) 0 (y 0-x 0).valMinAbs
  have h1 := root_axis_jet n V B hB (coordinatePoint x y 1) 1 (y 1-x 1).valMinAbs
  have h2 := root_axis_jet n V B hB (coordinatePoint x y 2) 2 (y 2-x 2).valMinAbs
  have h3 := root_axis_jet n V B hB (coordinatePoint x y 3) 3 (y 3-x 3).valMinAbs
  have hh := jet_mul (by positivity) (by positivity)
    (jet_mul (by positivity) (by positivity) (jet_mul (by positivity) (by positivity) h0 h1) h2) h3
  convert hh using 1
  · simp only [WilsonKineticReference.connector,quaternion_mul]
  · simp only [connectorLength,Fin.sum_univ_four,Nat.cast_add]
    ring

private lemma root_plaquette_jet (n : ℕ) (V : Field n) (B : Tangent n)
    (hB : ∀ i,‖B i‖ ≤ 1) (p : Plaquette 4 (doubleIndex n)) :
    JetBoundAt (fun A : Tangent n => quaternion (holonomy (fun i => rootedChart n V A (linkAt p i)))) B 12 := by
  have hh := jet_mul (by norm_num) (by norm_num)
    (jet_mul (by norm_num) (by norm_num)
      (jet_mul (by norm_num) (by norm_num) (root_link_jet n V B hB (linkAt p 0))
        (root_link_jet n V B hB (linkAt p 1)))
      (jet_star (root_link_jet n V B hB (linkAt p 2))))
    (jet_star (root_link_jet n V B hB (linkAt p 3)))
  simpa only [holonomy,quaternion_mul,SU2WilsonAveragedLinearization.quaternion_inv_star,
    show (3+3+3+3:ℝ)=12 by norm_num] using hh

private lemma root_basedPlaquette_jet (n : ℕ) (V : Field n) (B : Tangent n)
    (hB : ∀ i,‖B i‖ ≤ 1) (x : Site 4 (doubleIndex n)) (p : Plaquette 4 (doubleIndex n)) :
    JetBoundAt (fun A : Tangent n => quaternion (basedPlaquette (rootedChart n V A) x p)) B
      (3*(2*(connectorLength x p.1:ℝ)+4)) := by
  have hc := root_connector_jet n V B hB x p.1
  have hh := jet_mul (by positivity) (by positivity)
    (jet_mul (by positivity) (by norm_num : (0:ℝ) ≤ 12) hc (root_plaquette_jet n V B hB p)) (jet_star hc)
  convert hh using 1
  · simp only [basedPlaquette,quaternion_mul,SU2WilsonAveragedLinearization.quaternion_inv_star]
  · ring

/-- The actual reference chord has a polynomial connector cost in the rooted chart. -/
theorem basedChord_response (n : ℕ) (V : Field n) (B : Tangent n)
    (hB : ∀ i,‖B i‖ ≤ 1) (x : Site 4 (doubleIndex n)) (p : Plaquette 4 (doubleIndex n)) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun A : Tangent n => WilsonKineticCompletion.chord
      (basedPlaquette (rootedChart n V A) x p)) B‖ ≤
        3^k*(2*(2*(connectorLength x p.1:ℝ)+4)^k) := by
  have hh := root_basedPlaquette_jet n V B hB x p
  by_cases hk : k=0
  · subst k
    simp only [norm_iteratedFDeriv_zero,pow_zero,mul_one,one_mul,WilsonKineticCompletion.chord]
    exact (norm_sub_le _ _).trans (by simp only [norm_quaternion,norm_one];norm_num)
  · rw [show (fun A : Tangent n => WilsonKineticCompletion.chord (basedPlaquette (rootedChart n V A) x p))=
        (fun A : Tangent n => quaternion (basedPlaquette (rootedChart n V A) x p))-(fun _ => (1:ℍ)) by rfl,
      iteratedFDeriv_sub_apply (hh.1.of_le (by simp)).contDiffAt contDiffAt_const,
      iteratedFDeriv_const_of_ne hk,Pi.zero_apply,sub_zero]
    apply (hh.2 k).trans
    rw [mul_pow]
    have hpos : 0 ≤ (3:ℝ)^k*(2*(connectorLength x p.1:ℝ)+4)^k := by positivity
    nlinarith only [hpos]

theorem weighted_basedChord_response (n j : ℕ) (V : Field n) (B : Tangent n)
    (hB : ∀ i,‖B i‖ ≤ 1) (p : Plaquette 4 (doubleIndex n)) (k : ℕ) :
    (∑ y : Site 4 (doubleIndex n),
      Real.exp (WilsonKineticResponse.responseRate*dist (p.1,(0:Fin 4)) (y,(0:Fin 4)))*
      ‖factorKernel (doubleIndex n) j p.2.1.1 p.2.1.2 p.1 y‖*
      ‖iteratedFDeriv ℝ k (fun A : Tangent n => WilsonKineticCompletion.chord
        (basedPlaquette (rootedChart n V A) p.1 (y,p.2))) B‖) ≤
      3^k*WilsonKineticResponse.responseBudget k := by
  calc
    _ ≤ ∑ y : Site 4 (doubleIndex n),
      Real.exp (WilsonKineticResponse.responseRate*dist (p.1,(0:Fin 4)) (y,(0:Fin 4)))*
      ‖factorKernel (doubleIndex n) j p.2.1.1 p.2.1.2 p.1 y‖*
      (3^k*(2*(2*(connectorLength p.1 y:ℝ)+4)^k)) :=
        Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left
          (basedChord_response n V B hB p.1 (y,p.2) k) (by positivity))
    _ = (2*3^k)*(∑ y : Site 4 (doubleIndex n),
      Real.exp (WilsonKineticResponse.responseRate*dist (p.1,(0:Fin 4)) (y,(0:Fin 4)))*
      ‖factorKernel (doubleIndex n) j p.2.1.1 p.2.1.2 p.1 y‖*(2*(connectorLength p.1 y:ℝ)+4)^k) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      ring
    _ ≤ (2*3^k)*(WilsonKineticResponse.responseBudget k/2) :=
      mul_le_mul_of_nonneg_left (WilsonKineticResponse.factorKernel_connector_budget _ _ _ _ _ _) (by positivity)
    _ = _ := by ring

lemma contDiff_basedChord (n : ℕ) (V : Field n) (x : Site 4 (doubleIndex n))
    (p : Plaquette 4 (doubleIndex n)) :
    ContDiff ℝ ω (fun A : Tangent n => WilsonKineticCompletion.chord
      (basedPlaquette (rootedChart n V A) x p)) :=
  (root_basedPlaquette_jet n V 0 (by simp) x p).1.sub contDiff_const

lemma contDiff_pairTerm (n j : ℕ) (V : Field n) (p : Plaquette 4 (doubleIndex n))
    (y z : Site 4 (doubleIndex n)) :
    ContDiff ℝ ω (fun A : Tangent n => WilsonKineticResponse.pairTerm j p y z (rootedChart n V A)) :=
  contDiff_const.mul ((contDiff_basedChord n V p.1 (y,p.2)).inner ℝ (contDiff_basedChord n V p.1 (z,p.2)))

lemma potential_response (n : ℕ) (V : Field n) (B : Tangent n) (hB : ∀ i,‖B i‖ ≤ 1)
    (p : Plaquette 4 (doubleIndex n)) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun A : Tangent n =>
      potential (holonomy (fun i => rootedChart n V A (linkAt p i)))) B‖ ≤ 2*12^k := by
  by_cases hk : k=0
  · subst k
    simp only [norm_iteratedFDeriv_zero,Real.norm_eq_abs,pow_zero,mul_one]
    exact (abs_of_nonneg (potential_bounds _).1).trans_le (potential_bounds _).2
  · have hh := finePlaquetteMark_jet_bound n V B hB p k hk
    exact hh.trans (by nlinarith only [pow_nonneg (by norm_num : (0:ℝ) ≤ 12) k])

/-- Actual ordered pair interactions, with every repeated-link contact retained. -/
theorem pairTerm_response (n j : ℕ) (V : Field n) (B : Tangent n)
    (hB : ∀ i,‖B i‖ ≤ 1) (p : Plaquette 4 (doubleIndex n))
    (y z : Site 4 (doubleIndex n)) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun A : Tangent n =>
      WilsonKineticResponse.pairTerm j p y z (rootedChart n V A)) B‖ ≤
        3^k*WilsonKineticResponse.pairJetMajorant j p y z k := by
  let f := fun A : Tangent n => WilsonKineticCompletion.chord (basedPlaquette (rootedChart n V A) p.1 (y,p.2))
  let g := fun A : Tangent n => WilsonKineticCompletion.chord (basedPlaquette (rootedChart n V A) p.1 (z,p.2))
  have hf : ContDiff ℝ ω f := (root_basedPlaquette_jet n V B hB p.1 (y,p.2)).1.sub contDiff_const
  have hg : ContDiff ℝ ω g := (root_basedPlaquette_jet n V B hB p.1 (z,p.2)).1.sub contDiff_const
  have hinner := norm_inner_jet_le hf hg
    (a := 3*(2*(connectorLength p.1 y:ℝ)+4))
    (b := 3*(2*(connectorLength p.1 z:ℝ)+4)) (C := 2) (D := 2)
    (by positivity) (by positivity) (by norm_num) (by norm_num) B
    (fun i => by
      have hh := basedChord_response n V B hB p.1 (y,p.2) i
      simpa only [mul_pow,mul_comm,mul_left_comm,mul_assoc] using hh)
    (fun i => by
      have hh := basedChord_response n V B hB p.1 (z,p.2) i
      simpa only [mul_pow,mul_comm,mul_left_comm,mul_assoc] using hh) k
  have he : (fun A : Tangent n => WilsonKineticResponse.pairTerm j p y z (rootedChart n V A))=
      (fun A => ((1/2:ℝ)*WilsonKineticResponse.pairCoefficient j p y z) • ⟪f A,g A⟫_ℝ) := rfl
  rw [he,iteratedFDeriv_const_smul_apply' ((hf.inner ℝ hg).of_le (by simp)).contDiffAt,
    norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  have hh := mul_le_mul
    (mul_le_mul_of_nonneg_left (WilsonKineticResponse.abs_pairCoefficient_le j p y z)
      (by norm_num : (0:ℝ) ≤ 1/2)) hinner (norm_nonneg _) (by positivity)
  apply hh.trans_eq
  unfold WilsonKineticResponse.pairJetMajorant
  rw [show 3*(2*(connectorLength p.1 y:ℝ)+4)+3*(2*(connectorLength p.1 z:ℝ)+4)=
    3*(2*(connectorLength p.1 y:ℝ)+4+(2*(connectorLength p.1 z:ℝ)+4)) by ring,mul_pow]
  ring

/-- Exponentially weighted reference pairs have a volume- and depth-uniform row budget. -/
theorem weighted_pair_response (n j : ℕ) (V : Field n) (B : Tangent n)
    (hB : ∀ i,‖B i‖ ≤ 1) (p : Plaquette 4 (doubleIndex n)) (k : ℕ) :
    (∑ y : Site 4 (doubleIndex n),∑ z : Site 4 (doubleIndex n),
      Real.exp (WilsonKineticResponse.responseRate*(dist (p.1,(0:Fin 4)) (y,(0:Fin 4))+
        dist (p.1,(0:Fin 4)) (z,(0:Fin 4))))*
      ‖iteratedFDeriv ℝ k (fun A : Tangent n =>
        WilsonKineticResponse.pairTerm j p y z (rootedChart n V A)) B‖) ≤
        3^k*WilsonKineticResponse.pairResponseBudget k := by
  calc
    _ ≤ ∑ y : Site 4 (doubleIndex n),∑ z : Site 4 (doubleIndex n),
      Real.exp (WilsonKineticResponse.responseRate*(dist (p.1,(0:Fin 4)) (y,(0:Fin 4))+
        dist (p.1,(0:Fin 4)) (z,(0:Fin 4))))*
      (3^k*WilsonKineticResponse.pairJetMajorant j p y z k) :=
      Finset.sum_le_sum (fun y _ => Finset.sum_le_sum (fun z _ =>
        mul_le_mul_of_nonneg_left (pairTerm_response n j V B hB p y z k) (Real.exp_nonneg _)))
    _ = 3^k*(∑ y : Site 4 (doubleIndex n),∑ z : Site 4 (doubleIndex n),
      Real.exp (WilsonKineticResponse.responseRate*(dist (p.1,(0:Fin 4)) (y,(0:Fin 4))+
        dist (p.1,(0:Fin 4)) (z,(0:Fin 4))))*WilsonKineticResponse.pairJetMajorant j p y z k) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro z _
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (WilsonKineticResponse.weighted_pair_majorant _ _ _ _) (by positivity)

/-- Every reference anchor has an all-order rooted-coordinate response budget. -/
theorem energyTerm_response (n j : ℕ) (V : Field n) (B : Tangent n)
    (hB : ∀ i,‖B i‖ ≤ 1) (p : Plaquette 4 (doubleIndex n)) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun A : Tangent n => energyTerm j (rootedChart n V A) p) B‖ ≤
      3^k*WilsonKineticResponse.energyTermResponseBudget k := by
  let W := fun A : Tangent n => potential (holonomy (fun i => rootedChart n V A (linkAt p i)))
  let P := fun A : Tangent n => ∑ y : Site 4 (doubleIndex n),∑ z : Site 4 (doubleIndex n),
    WilsonKineticResponse.pairTerm j p y z (rootedChart n V A)
  have hW : ContDiff ℝ ω W := contDiff_finePlaquetteMark n 0 V p
  have hP : ContDiff ℝ ω P := ContDiff.sum (fun y _ => ContDiff.sum (fun z _ => contDiff_pairTerm n j V p y z))
  have hdP : iteratedFDeriv ℝ k P B=
      ∑ y : Site 4 (doubleIndex n),∑ z : Site 4 (doubleIndex n),
        iteratedFDeriv ℝ k (fun A : Tangent n => WilsonKineticResponse.pairTerm j p y z (rootedChart n V A)) B := by
    unfold P
    rw [iteratedFDeriv_fun_sum_apply (fun y _ =>
      ((ContDiff.sum (fun z _ => contDiff_pairTerm n j V p y z)).of_le (by simp)).contDiffAt)]
    apply Finset.sum_congr rfl
    intro y _
    exact iteratedFDeriv_fun_sum_apply (fun z _ => ((contDiff_pairTerm n j V p y z).of_le (by simp)).contDiffAt)
  have hPb : ‖iteratedFDeriv ℝ k P B‖ ≤ 3^k*WilsonKineticResponse.pairResponseBudget k := by
    rw [hdP]
    apply ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun y _ => norm_sum_le _ _))).trans
    apply le_trans _ (weighted_pair_response n j V B hB p k)
    apply Finset.sum_le_sum
    intro y _
    apply Finset.sum_le_sum
    intro z _
    exact le_mul_of_one_le_left (norm_nonneg _)
      (Real.one_le_exp (mul_nonneg WilsonKineticResponse.responseRate_pos.le (add_nonneg dist_nonneg dist_nonneg)))
  have he : (fun A : Tangent n => energyTerm j (rootedChart n V A) p)=(fun A => wilsonReserve • W A)+P := by
    funext A
    exact WilsonKineticResponse.energyTerm_eq_pairs j p (rootedChart n V A)
  rw [he,iteratedFDeriv_add_apply ((hW.const_smul wilsonReserve).of_le (by simp)).contDiffAt
    (hP.of_le (by simp)).contDiffAt,iteratedFDeriv_const_smul_apply' (hW.of_le (by simp)).contDiffAt]
  calc
    _ ≤ wilsonReserve*‖iteratedFDeriv ℝ k W B‖+‖iteratedFDeriv ℝ k P B‖ := by
      simpa only [norm_smul,Real.norm_of_nonneg wilsonReserve_pos.le] using
        norm_add_le (wilsonReserve • iteratedFDeriv ℝ k W B) (iteratedFDeriv ℝ k P B)
    _ ≤ wilsonReserve*(2*12^k)+3^k*WilsonKineticResponse.pairResponseBudget k :=
      add_le_add (mul_le_mul_of_nonneg_left (potential_response n V B hB p k) wilsonReserve_pos.le) hPb
    _ = _ := by
      unfold WilsonKineticResponse.energyTermResponseBudget
      rw [show (12:ℝ)=3*4 by norm_num,mul_pow]
      ring

def pairRootSupport (n : ℕ) (p : Plaquette 4 (doubleIndex n))
    (y z : Site 4 (doubleIndex n)) : Finset (RootIndex n) :=
  (pairEdges p y z).biUnion (rootSupport n)

lemma mem_pairRootSupport (n : ℕ) (p : Plaquette 4 (doubleIndex n))
    (y z : Site 4 (doubleIndex n)) (i : RootIndex n) :
    i∈pairRootSupport n p y z ↔ rootLink n i∈pairEdges p y z := by
  simp only [pairRootSupport,Finset.mem_biUnion,mem_rootSupport]
  constructor
  · rintro ⟨e,he,hie⟩
    simpa only [hie] using he
  · intro hi
    exact ⟨rootLink n i,hi,rfl⟩

lemma pairTerm_root_depends (n j : ℕ) (V : Field n) (p : Plaquette 4 (doubleIndex n))
    (y z : Site 4 (doubleIndex n)) (X Y : Tangent n)
    (h : ∀ i∈pairRootSupport n p y z,X i=Y i) :
    WilsonKineticResponse.pairTerm j p y z (rootedChart n V X)=
      WilsonKineticResponse.pairTerm j p y z (rootedChart n V Y) := by
  apply pairTerm_depends
  intro e he
  apply rootedSection_depends
  intro i hi
  exact congrArg expChart (h i (mem_biUnion.mpr ⟨e,he,hi⟩))

/-- The mixed second response is localized to the actual path roots. -/
theorem pairTerm_hessian_local (n j : ℕ) (V : Field n) (B A : Tangent n)
    (hB : ∀ i,‖B i‖ ≤ 1) (p : Plaquette 4 (doubleIndex n))
    (y z : Site 4 (doubleIndex n)) :
    |iteratedFDeriv ℝ 2 (fun X : Tangent n =>
      WilsonKineticResponse.pairTerm j p y z (rootedChart n V X)) B ![A,A]| ≤
      (9*WilsonKineticResponse.pairJetMajorant j p y z 2)*
        (∑ i∈pairRootSupport n p y z,‖A i‖^2) := by
  let S := pairRootSupport n p y z
  let P := projectSupport n S
  let F := fun X : Tangent n => WilsonKineticResponse.pairTerm j p y z (rootedChart n V X)
  have he : F=F ∘ P := by
    funext X
    apply pairTerm_root_depends n j V p y z
    intro i hi
    change i∈S at hi
    change X i=projectSupport n S X i
    simp only [projectSupport_apply,hi,ite_true]
  have hd : iteratedFDeriv ℝ 2 F B=
      (iteratedFDeriv ℝ 2 F (P B)).compContinuousLinearMap (fun _ => P) := by
    calc
      _ = iteratedFDeriv ℝ 2 (F ∘ P) B := congrArg (fun f => iteratedFDeriv ℝ 2 f B) he
      _ = _ := P.iteratedFDeriv_comp_right (contDiff_pairTerm n j V p y z) B (by simp)
  have hPB (i : RootIndex n) : ‖P B i‖ ≤ 1 := by
    dsimp only [P]
    rw [projectSupport_apply]
    split_ifs
    · exact hB i
    · norm_num
  have hbound := pairTerm_response n j V (P B) hPB p y z 2
  norm_num only [show (3:ℝ)^2=9 by norm_num] at hbound
  change |iteratedFDeriv ℝ 2 F B ![A,A]| ≤ _
  rw [hd,ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hh := (iteratedFDeriv ℝ 2 F (P B)).le_opNorm (fun i : Fin 2 => P (![A,A] i))
  simp only [Real.norm_eq_abs,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at hh
  have hp : ‖P A‖*‖P A‖ ≤ ∑ i∈S,‖A i‖^2 := by
    simpa only [←sq] using projectSupport_square n S A
  exact hh.trans ((mul_le_mul hbound hp (by positivity)
    (mul_nonneg (by norm_num) (WilsonKineticResponse.pairJetMajorant_nonneg _ _ _ _ _))).trans_eq (by ring))

/-- Any nonnegative supported pair row budget controls selected root masses. -/
lemma selected_pair_support_sum_of_incidence (n : ℕ)
    (T : Finset (Plaquette 4 (doubleIndex n)))
    (c : Plaquette 4 (doubleIndex n) → Site 4 (doubleIndex n) → Site 4 (doubleIndex n) → ℝ)
    (hc : ∀ p y z,0 ≤ c p y z) (a : RootIndex n → ℝ) (ha : ∀ i,0 ≤ a i) {C : ℝ}
    (hrows : ∀ e : Link 4 (doubleIndex n),
      (∑ p : Plaquette 4 (doubleIndex n),∑ y : Site 4 (doubleIndex n),∑ z : Site 4 (doubleIndex n),
        if e∈pairEdges p y z then c p y z else 0) ≤ C) :
    (∑ p∈T,∑ y : Site 4 (doubleIndex n),∑ z : Site 4 (doubleIndex n),
      c p y z*(∑ i∈pairRootSupport n p y z,a i)) ≤ C*(∑ i : RootIndex n,a i) := by
  let F := Plaquette 4 (doubleIndex n) × Site 4 (doubleIndex n) × Site 4 (doubleIndex n)
  let S := fun f : F => pairRootSupport n f.1 f.2.1 f.2.2
  let w := fun f : F => if f.1∈T then c f.1 f.2.1 f.2.2 else 0
  have hrow (i : RootIndex n) : (∑ f : F,if i∈S f then w f else 0) ≤ C := by
    have hp (f : F) : (if i∈S f then w f else 0) ≤
        (if rootLink n i∈pairEdges f.1 f.2.1 f.2.2 then c f.1 f.2.1 f.2.2 else 0) := by
      dsimp only [S,w]
      simp only [mem_pairRootSupport]
      split_ifs <;> first | exact le_rfl | exact hc _ _ _
    apply (Finset.sum_le_sum (fun f _ => hp f)).trans
    simpa only [F,Fintype.sum_prod_type] using hrows (rootLink n i)
  have hh := weighted_support_sum_le S w a ha hrow
  simpa [F,Fintype.sum_prod_type,S,w,ite_mul,Finset.sum_ite_irrel] using hh

/-- Selected anchors obey the same local row budget as the full reference. -/
lemma selected_pair_support_sum_le (n j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n)))
    (a : RootIndex n → ℝ) (ha : ∀ i,0 ≤ a i) :
    (∑ p∈T,∑ y : Site 4 (doubleIndex n),∑ z : Site 4 (doubleIndex n),
      WilsonKineticResponse.pairJetMajorant j p y z 2*(∑ i∈pairRootSupport n p y z,a i)) ≤
        (6*WilsonKineticResponse.pairResponseBudget 3)*(∑ i : RootIndex n,a i) :=
  selected_pair_support_sum_of_incidence n T (fun p y z => WilsonKineticResponse.pairJetMajorant j p y z 2)
    (fun _ _ _ => WilsonKineticResponse.pairJetMajorant_nonneg _ _ _ _ _) a ha
    (fun e => pair_incidence_le (doubleIndex n) j e 2)

def pairEnergy (n j : ℕ) (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n)))
    (X : Tangent n) : ℝ :=
  ∑ p∈T,∑ y : Site 4 (doubleIndex n),∑ z : Site 4 (doubleIndex n),
    WilsonKineticResponse.pairTerm j p y z (rootedChart n V X)

lemma contDiff_pairEnergy (n j : ℕ) (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n))) :
    ContDiff ℝ ω (pairEnergy n j V T) :=
  ContDiff.sum (fun p _ => ContDiff.sum (fun y _ => ContDiff.sum (fun z _ => contDiff_pairTerm n j V p y z)))

lemma iteratedFDeriv_pairEnergy (n j : ℕ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (B : Tangent n) (k : ℕ) : iteratedFDeriv ℝ k (pairEnergy n j V T) B=
    ∑ p∈T,∑ y : Site 4 (doubleIndex n),∑ z : Site 4 (doubleIndex n),
      iteratedFDeriv ℝ k (fun X : Tangent n =>
        WilsonKineticResponse.pairTerm j p y z (rootedChart n V X)) B := by
  unfold pairEnergy
  rw [iteratedFDeriv_fun_sum_apply (fun p (_ : p∈T) =>
    ((ContDiff.sum (fun y _ => ContDiff.sum (fun z _ => contDiff_pairTerm n j V p y z))).of_le (by simp)).contDiffAt)]
  apply Finset.sum_congr rfl
  intro p _
  rw [iteratedFDeriv_fun_sum_apply (fun y _ =>
    ((ContDiff.sum (fun z _ => contDiff_pairTerm n j V p y z)).of_le (by simp)).contDiffAt)]
  apply Finset.sum_congr rfl
  intro y _
  exact iteratedFDeriv_fun_sum_apply (fun z _ => ((contDiff_pairTerm n j V p y z).of_le (by simp)).contDiffAt)

/-- A mass bound for every selected nonlocal pair interaction, uniform in volume and depth. -/
theorem pairEnergy_hessian_bound (n j : ℕ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (B A : Tangent n) (hB : ∀ i,‖B i‖ ≤ 1) :
    |iteratedFDeriv ℝ 2 (pairEnergy n j V T) B ![A,A]| ≤
      (54*WilsonKineticResponse.pairResponseBudget 3)*mass A := by
  rw [iteratedFDeriv_pairEnergy]
  simp only [_root_.sum_apply]
  calc
    _ ≤ ∑ p∈T,∑ y : Site 4 (doubleIndex n),∑ z : Site 4 (doubleIndex n),
      |iteratedFDeriv ℝ 2 (fun X : Tangent n => WilsonKineticResponse.pairTerm j p y z (rootedChart n V X)) B ![A,A]| :=
      (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun p _ =>
        (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun y _ => abs_sum_le_sum_abs _ _))))
    _ ≤ ∑ p∈T,∑ y : Site 4 (doubleIndex n),∑ z : Site 4 (doubleIndex n),
      (9*WilsonKineticResponse.pairJetMajorant j p y z 2)*
        (∑ i∈pairRootSupport n p y z,‖A i‖^2) :=
      Finset.sum_le_sum (fun p _ => Finset.sum_le_sum (fun y _ =>
        Finset.sum_le_sum (fun z _ => pairTerm_hessian_local n j V B A hB p y z)))
    _ = 9*(∑ p∈T,∑ y : Site 4 (doubleIndex n),∑ z : Site 4 (doubleIndex n),
      WilsonKineticResponse.pairJetMajorant j p y z 2*(∑ i∈pairRootSupport n p y z,‖A i‖^2)) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro z _
      ring
    _ ≤ 9*((6*WilsonKineticResponse.pairResponseBudget 3)*(∑ i : RootIndex n,‖A i‖^2)) :=
      mul_le_mul_of_nonneg_left (selected_pair_support_sum_le n j T (fun i => ‖A i‖^2)
        (fun _ => sq_nonneg _)) (by norm_num)
    _ = _ := by unfold mass;ring

lemma energy_eq_wilson_add_pairs (n j : ℕ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) :
    (fun X : Tangent n => energy j T (rootedChart n V X))=
      (fun X : Tangent n => wilsonReserve*WilsonConditionalSources.selectedEnergy n V T X)+pairEnergy n j V T := by
  funext X
  unfold energy pairEnergy WilsonConditionalSources.selectedEnergy
  simp_rw [WilsonKineticResponse.energyTerm_eq_pairs]
  rw [Finset.sum_add_distrib,←Finset.mul_sum]
  rfl

lemma contDiff_energy (n j : ℕ) (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n))) :
    ContDiff ℝ ω (fun X : Tangent n => energy j T (rootedChart n V X)) := by
  rw [energy_eq_wilson_add_pairs]
  exact (contDiff_const.mul (WilsonConditionalSources.contDiff_selectedEnergy n V T)).add (contDiff_pairEnergy n j V T)

/-- The reference source has a counting-mass Hessian budget fixed before
volume, reference depth, selected anchors and retained background. -/
def referenceHessianBudget : ℝ := 9648*wilsonReserve+54*WilsonKineticResponse.pairResponseBudget 3

lemma referenceHessianBudget_pos : 0<referenceHessianBudget := by
  have hp : 0 ≤ WilsonKineticResponse.pairResponseBudget 3 := by
    unfold WilsonKineticResponse.pairResponseBudget
    positivity [WilsonKineticResponse.responseOrder_pos 3]
  unfold referenceHessianBudget
  exact add_pos_of_pos_of_nonneg (mul_pos (by norm_num) wilsonReserve_pos)
    (mul_nonneg (by norm_num) hp)

theorem reference_hessian_bound (n j : ℕ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (B A : Tangent n) (hB : ∀ i,‖B i‖ ≤ 1) :
    |fderiv ℝ (fderiv ℝ (fun X : Tangent n => energy j T (rootedChart n V X))) B A A| ≤
      referenceHessianBudget*mass A := by
  have hw := WilsonConditionalSources.selectedEnergy_hessian_bound n V T B A hB
  have hp := pairEnergy_hessian_bound n j V T B A hB
  have he (f : Tangent n → ℝ) :
      iteratedFDeriv ℝ 2 f B ![A,A]=fderiv ℝ (fderiv ℝ f) B A A := by
    simp only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
  rw [←he]
  rw [energy_eq_wilson_add_pairs]
  have hc := WilsonConditionalSources.contDiff_selectedEnergy n V T
  have hpC := contDiff_pairEnergy n j V T
  change |iteratedFDeriv ℝ 2 ((fun X : Tangent n => wilsonReserve •
    WilsonConditionalSources.selectedEnergy n V T X)+pairEnergy n j V T) B ![A,A]| ≤ _
  rw [iteratedFDeriv_add_apply ((hc.const_smul wilsonReserve).of_le (by simp)).contDiffAt
    (hpC.of_le (by simp)).contDiffAt]
  change |((iteratedFDeriv ℝ 2 (fun X : Tangent n => wilsonReserve •
    WilsonConditionalSources.selectedEnergy n V T X) B)+iteratedFDeriv ℝ 2 (pairEnergy n j V T) B) ![A,A]| ≤ _
  rw [iteratedFDeriv_const_smul_apply' (hc.of_le (by simp)).contDiffAt]
  simp only [ContinuousMultilinearMap.add_apply,ContinuousMultilinearMap.smul_apply,smul_eq_mul]
  calc
    _ ≤ |wilsonReserve*iteratedFDeriv ℝ 2 (WilsonConditionalSources.selectedEnergy n V T) B ![A,A]|+
      |iteratedFDeriv ℝ 2 (pairEnergy n j V T) B ![A,A]| := abs_add_le _ _
    _ ≤ wilsonReserve*(9648*mass A)+(54*WilsonKineticResponse.pairResponseBudget 3)*mass A := by
      rw [abs_mul,abs_of_pos wilsonReserve_pos,he]
      exact add_le_add (mul_le_mul_of_nonneg_left hw wilsonReserve_pos.le) hp
    _ = _ := by unfold referenceHessianBudget;ring

section SourceCalibration
open WilsonKineticResponse SU2WilsonAveragedGaussianAnalytic SU2WilsonAveragedStability
open Mettapedia.Analysis

attribute [local irreducible] localHistoryCoercivity in
private lemma rate_budget_small : sourceRate*referenceHessianBudget ≤ (1:ℝ)/1000000000 := by
  have hd := WilsonKineticCalibration.factorDecayRate_lower
  have hd0 := factorDecayRate_pos
  have hσ := sourceRate_pos.le
  have hCE : kernelBudget^2 ≤ energyUpper := by
    unfold energyUpper
    linarith only [wilsonReserve_pos]
  have hCW : wilsonReserve ≤ energyUpper := le_add_of_nonneg_right (sq_nonneg _)
  have hsk := (mul_le_mul_of_nonneg_left hCE hσ).trans sourceRate_mul_upper
  have hsw := (mul_le_mul_of_nonneg_left hCW hσ).trans sourceRate_mul_upper
  have he : Real.exp (factorDecayRate/4) ≤ 3 :=
    (Real.exp_le_exp.mpr (by linarith only [WilsonKineticCalibration.factorDecayRate_le_one])).trans Real.exp_one_lt_three.le
  have hinv : 1/factorDecayRate ≤ (10:ℝ)^38 := by
    apply (div_le_iff₀ hd0).mpr
    nlinarith only [hd]
  have hpoly : (32/factorDecayRate)^3 ≤ (32*(10:ℝ)^38)^3 :=
    pow_le_pow_left₀ (div_nonneg (by norm_num) hd0.le)
      (by simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hinv (by norm_num : (0:ℝ) ≤ 32)) 3
  have hpair : pairResponseBudget 3=12*Real.exp (factorDecayRate/4)*(32/factorDecayRate)^3*kernelBudget^2 := by
    unfold pairResponseBudget responseOrder kernelBudget
    norm_num only [Nat.factorial, Nat.cast_ofNat, Nat.cast_one]
    field_simp [hd0.ne']
    ring
  have hcoef : (54*12:ℝ)*Real.exp (factorDecayRate/4)*(32/factorDecayRate)^3 ≤
      (54*12:ℝ)*3*(32*(10:ℝ)^38)^3 := by
    exact mul_le_mul (mul_le_mul_of_nonneg_left he (by norm_num)) hpoly
      (by positivity) (by norm_num)
  have hh := mul_le_mul hcoef hsk (mul_nonneg hσ (sq_nonneg _)) (by norm_num)
  have hh' : sourceRate*(54*pairResponseBudget 3) ≤
      ((54*12:ℝ)*3*(32*(10:ℝ)^38)^3)*(localHistoryCoercivity 4/16) := by
    convert! hh using 1
    rw [hpair]
    ring
  have hw := mul_le_mul_of_nonneg_left hsw (by norm_num : (0:ℝ) ≤ 9648)
  have hK := mul_le_mul_of_nonneg_left WilsonKineticCalibration.localHistoryCoercivity_upper
    (by norm_num : (0:ℝ) ≤ (9648+(54*12:ℝ)*3*(32*(10:ℝ)^38)^3)/16)
  unfold referenceHessianBudget
  nlinarith only [hh',hw,hK]

private lemma centerGap_lower : (1:ℝ)/1048704 ≤ WilsonConditionalCenter.centerGap := by
  have hden : 0<Real.pi^2*65544 := by positivity [Real.pi_pos]
  have he : WilsonConditionalCenter.centerGap=1/(Real.pi^2*65544) := by
    norm_num [WilsonConditionalCenter.centerGap,WilsonConditionalKinetic.kineticRate]
    ring
  rw [he]
  apply (le_div_iff₀ hden).mpr
  have hp := pow_le_pow_left₀ Real.pi_pos.le Real.pi_le_four 2
  norm_num only [show (4:ℝ)^2=16 by norm_num] at hp
  nlinarith only [hp]

theorem frozen_rate_hessian_budget : sourceRate*referenceHessianBudget ≤ WilsonConditionalCenter.centerGap/4 := by
  linarith only [rate_budget_small,centerGap_lower]

end SourceCalibration

open WilsonConditionalCenter WilsonConditionalKinetic

/-- The actual primitive chart Hamiltonian tilted by the selected positive reference. -/
def referenceSourceHamiltonian (n j : ℕ) (β α : ℝ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (t : ℝ) (X : Tangent n) : ℝ :=
  hamiltonian n β α V X-t*β*energy j T (rootedChart n V X)

lemma referenceSourceHamiltonian_hessian (n j : ℕ) (β α : ℝ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (t : ℝ) (B A C : Tangent n)
    (hB : ∀ i,‖B i‖ ≤ calibratedRadius) :
    fderiv ℝ (fderiv ℝ (referenceSourceHamiltonian n j β α V T t)) B A C=
      fderiv ℝ (fderiv ℝ (hamiltonian n β α V)) B A C-
      t*β*fderiv ℝ (fderiv ℝ (fun X : Tangent n => energy j T (rootedChart n V X))) B A C := by
  have hH := contDiffAt_hamiltonian n β α V B calibratedRadius_pos.le (min_le_left _ _) hB
  have hF : ContDiffAt ℝ 2 (fun X : Tangent n => energy j T (rootedChart n V X)) B :=
    ((contDiff_energy n j V T).of_le (by simp : (2:ℕ∞ω) ≤ ω)).contDiffAt
  have heq : referenceSourceHamiltonian n j β α V T t=(hamiltonian n β α V)-
      (fun X : Tangent n => (t*β) • energy j T (rootedChart n V X)) := rfl
  rw [heq]
  have hh := iteratedFDeriv_sub_apply hH (hF.const_smul (t*β))
  rw [iteratedFDeriv_const_smul_apply' (a := t*β) hF] at hh
  have he := congrArg (fun L : (Tangent n) [×2]→L[ℝ] ℝ => L ![A,C]) hh
  simpa only [_root_.sub_apply,_root_.smul_apply,smul_eq_mul,iteratedFDeriv_two_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one] using he

/-- The frozen positive-reference source preserves three quarters of the
primitive conditional counting-mass reserve. This is a chart Hessian
statement, not a normalized source or a generated-law theorem. -/
theorem referenceSourceHamiltonian_hessian_lower (n j : ℕ) {α β p t : ℝ}
    (hα4 : 4 ≤ α) (hα8 : α ≤ 8) (hp : 0 ≤ p) (hβ : 0<β)
    (hlarge : thermalThreshold 4 p ≤ β) (ht0 : 0 ≤ t)
    (ht : t ≤ WilsonKineticResponse.sourceRate) (V : Field n) (B A : Tangent n)
    (hB : ∀ i,‖B i‖ ≤ calibratedRadius)
    (hV : ∀ q : Plaquette 4 n,
      ‖quaternion (holonomy (fun i => V (linkAt q i)))-1‖ ≤ p/Real.sqrt β)
    (T : Finset (Plaquette 4 (doubleIndex n))) :
    (3*β*centerGap/4)*mass A ≤
      fderiv ℝ (fderiv ℝ (referenceSourceHamiltonian n j β α V T t)) B A A := by
  rw [referenceSourceHamiltonian_hessian n j β α V T t B A A hB]
  have hbase := hamiltonian_hessian_lower n hα4 hα8 hp hβ hlarge V B A hB hV
  have hE := (abs_le.mp (reference_hessian_bound n j V T B A
    (fun i => (hB i).trans ((min_le_left _ _).trans (by norm_num))))).2
  have htB := (mul_le_mul_of_nonneg_right ht referenceHessianBudget_pos.le).trans frozen_rate_hessian_budget
  have hloss := mul_le_mul_of_nonneg_left hE (mul_nonneg ht0 hβ.le)
  have hm : 0 ≤ mass A := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hc := mul_le_mul_of_nonneg_right htB (mul_nonneg hβ.le hm)
  nlinarith only [hbase,hloss,hc]

open SU2WilsonAveragedResolvent SU2WilsonAveragedHaarFrames

lemma pairRootSupport_distance_le (n : ℕ) (p : Plaquette 4 (doubleIndex n))
    (y z : Site 4 (doubleIndex n)) (i : RootIndex n) (hi : i∈pairRootSupport n p y z) :
    dist (origin n 0 i) (projectLink n 1 (p.1,(0:Fin 4))) ≤
      2*(2*(connectorLength p.1 y:ℝ)+4+(2*(connectorLength p.1 z:ℝ)+4)) := by
  change dist (projectLink n 1 (freeEdge n i)) (projectLink n 1 (p.1,(0:Fin 4))) ≤ _
  rw [←rootLink_eq_freeEdge]
  exact (projectLink_dist_le n 1 _ _).trans
    (pairEdges_distance_le p y z (rootLink n i) ((mem_pairRootSupport n p y z i).mp hi))

private lemma localWeight_bounds {I : Type*} [PseudoMetricSpace I] {η R : ℝ}
    (o i k : I) (hik : dist i k ≤ R) :
    Real.exp (-|η| *R)*localWeight η o k ≤ localWeight η o i ∧
      localWeight η o i ≤ Real.exp (|η| *R)*localWeight η o k := by
  have h1 := dist_triangle o k i
  have h2 := dist_triangle o i k
  rw [dist_comm k i] at h1
  have hd : |dist o i-dist o k| ≤ dist i k := by
    apply abs_le.mpr
    constructor <;> linarith only [h1,h2]
  have hmul := mul_le_mul_of_nonneg_left (hd.trans hik) (abs_nonneg η)
  have he : |(-η*dist o i)-(-η*dist o k)| ≤ |η| *R := by
    rw [show (-η*dist o i)-(-η*dist o k)=(-η)*(dist o i-dist o k) by ring,
      abs_mul,abs_neg]
    exact hmul
  have h := abs_le.mp he
  constructor
  · unfold localWeight
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [h.1]
  · unfold localWeight
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [h.2]

private lemma project_norm_mono (n : ℕ) (S : Finset (RootIndex n)) (A B : Tangent n)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ i∈S,‖A i‖ ≤ c*‖B i‖) :
    ‖projectSupport n S A‖ ≤ c*‖projectSupport n S B‖ := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hc (norm_nonneg _))).mpr
  intro i
  rw [projectSupport_apply]
  by_cases hi : i∈S
  · rw [ite_eq_left hi]
    have hb := norm_le_pi_norm (projectSupport n S B) i
    rw [projectSupport_apply,ite_eq_left hi] at hb
    exact (h i hi).trans (mul_le_mul_of_nonneg_left hb hc)
  · rw [ite_eq_right hi,norm_zero]
    positivity

private lemma project_scale_product (n : ℕ) (S : Finset (RootIndex n)) (A : Tangent n)
    (s : RootIndex n → ℝ) {m M : ℝ} (hm : 0<m) (hM : 0 ≤ M)
    (hs : ∀ i∈S,m ≤ s i ∧ s i ≤ M) :
    ‖projectSupport n S A‖*‖projectSupport n S (scale (fun i => (s i)^2) A)‖ ≤
      (M/m)*(∑ i∈S,‖scale s A i‖^2) := by
  let P := projectSupport n S
  have hA : ‖P A‖ ≤ (1/m)*‖P (scale s A)‖ := by
    apply project_norm_mono n S A (scale s A) (div_nonneg zero_le_one hm.le)
    intro i hi
    have hs0 : 0 ≤ s i := hm.le.trans (hs i hi).1
    have hsi : 1 ≤ (1/m)*s i := by
      rw [one_div_mul_eq_div]
      exact (le_div_iff₀ hm).mpr (by simpa only [one_mul] using (hs i hi).1)
    have hh := mul_le_mul_of_nonneg_right hsi (norm_nonneg (A i))
    simpa only [scale,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs0,one_mul,mul_assoc] using hh
  have hB : ‖P (scale (fun i => (s i)^2) A)‖ ≤ M*‖P (scale s A)‖ := by
    apply project_norm_mono n S (scale (fun i => (s i)^2) A) (scale s A) hM
    intro i hi
    have hs0 : 0 ≤ s i := hm.le.trans (hs i hi).1
    have hh := mul_le_mul_of_nonneg_right (hs i hi).2 (mul_nonneg hs0 (norm_nonneg (A i)))
    simpa only [scale,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs0,abs_of_nonneg (sq_nonneg (s i)),
      pow_two,abs_mul,mul_assoc] using hh
  have hh := mul_le_mul hA hB (norm_nonneg _) (mul_nonneg (div_nonneg zero_le_one hm.le) (norm_nonneg _))
  have hsquare := projectSupport_square n S (scale s A)
  calc
    _ ≤ ((1/m)*‖P (scale s A)‖)*(M*‖P (scale s A)‖) := hh
    _ = (M/m)*‖P (scale s A)‖^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsquare (div_nonneg hM hm.le)

/-- Exponential localization weights are comparable throughout a declared
support ball. This also applies to integer-path reference supports. -/
lemma localWeight_comparison {I : Type*} [PseudoMetricSpace I] {η R : ℝ}
    (o i k : I) (hik : dist i k ≤ R) :
    Real.exp (-|η| *R)*localWeight η o k ≤ localWeight η o i ∧
      localWeight η o i ≤ Real.exp (|η| *R)*localWeight η o k :=
  localWeight_bounds o i k hik

/-- A supported bilinear operator needs one weighted squared-mass budget,
with the ratio of the largest and smallest support weights. -/
lemma project_weighted_norm_product (n : ℕ) (S : Finset (RootIndex n)) (A : Tangent n)
    (s : RootIndex n → ℝ) {m M : ℝ} (hm : 0<m) (hM : 0≤M)
    (hs : ∀ i∈S,m≤s i ∧ s i≤M) :
    ‖projectSupport n S A‖*‖projectSupport n S (scale (fun i => (s i)^2) A)‖ ≤
      (M/m)*(∑ i∈S,‖scale s A i‖^2) :=
  project_scale_product n S A s hm hM hs

def referenceWeight (η : ℝ) (n : ℕ) (o i : RootIndex n) : ℝ :=
  localWeight η (origin n 0 o) (origin n 0 i)

/-- A supported operator estimate retains only one support incidence cost,
even after spatial localization. -/
theorem pairTerm_weighted_hessian_local (n j : ℕ) (V : Field n) (B A : Tangent n)
    (hB : ∀ i,‖B i‖ ≤ 1) (η : ℝ) (o : RootIndex n)
    (p : Plaquette 4 (doubleIndex n)) (y z : Site 4 (doubleIndex n)) :
    |iteratedFDeriv ℝ 2 (fun X : Tangent n =>
      WilsonKineticResponse.pairTerm j p y z (rootedChart n V X)) B
      ![A,scale (fun i => (referenceWeight η n o i)^2) A]| ≤
      (9*lengthWeightedMajorant (4*|η|) j p y z 2)*
        (∑ i∈pairRootSupport n p y z,‖scale (referenceWeight η n o) A i‖^2) := by
  let S := pairRootSupport n p y z
  let P := projectSupport n S
  let F := fun X : Tangent n => WilsonKineticResponse.pairTerm j p y z (rootedChart n V X)
  let w := referenceWeight η n o
  let L : ℝ := 2*(connectorLength p.1 y:ℝ)+4+(2*(connectorLength p.1 z:ℝ)+4)
  let b := localWeight η (origin n 0 o) (projectLink n 1 (p.1,(0:Fin 4)))
  let m := Real.exp (-|η| *(2*L))*b
  let M := Real.exp (|η| *(2*L))*b
  have hb : 0<b := localWeight_pos _ _ _
  have hm : 0<m := mul_pos (Real.exp_pos _) hb
  have hM : 0<M := mul_pos (Real.exp_pos _) hb
  have hs (i : RootIndex n) (hi : i∈S) : m ≤ w i ∧ w i ≤ M :=
    localWeight_bounds _ _ _ (pairRootSupport_distance_le n p y z i hi)
  have hratio : M/m=Real.exp (4*|η| *L) := by
    have he : M/m=Real.exp (|η| *(2*L))/Real.exp (-|η| *(2*L)) := by
      dsimp only [M,m]
      field_simp [hb.ne',Real.exp_ne_zero]
    rw [he,←Real.exp_sub]
    congr 1
    ring
  have hprod := project_scale_product n S A w hm hM.le hs
  rw [hratio] at hprod
  have he : F=F ∘ P := by
    funext X
    apply pairTerm_root_depends n j V p y z
    intro i hi
    change i∈S at hi
    change X i=projectSupport n S X i
    simp only [projectSupport_apply,hi,ite_true]
  have hd : iteratedFDeriv ℝ 2 F B=
      (iteratedFDeriv ℝ 2 F (P B)).compContinuousLinearMap (fun _ => P) := by
    calc
      _ = iteratedFDeriv ℝ 2 (F ∘ P) B := congrArg (fun f => iteratedFDeriv ℝ 2 f B) he
      _ = _ := P.iteratedFDeriv_comp_right (contDiff_pairTerm n j V p y z) B (by simp)
  have hPB (i : RootIndex n) : ‖P B i‖ ≤ 1 := by
    dsimp only [P]
    rw [projectSupport_apply]
    split_ifs
    · exact hB i
    · norm_num
  have hbound := pairTerm_response n j V (P B) hPB p y z 2
  norm_num only [show (3:ℝ)^2=9 by norm_num] at hbound
  change |iteratedFDeriv ℝ 2 F B ![A,scale (fun i => (w i)^2) A]| ≤ _
  rw [hd,ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hh := (iteratedFDeriv ℝ 2 F (P B)).le_opNorm
    (fun i : Fin 2 => P (![A,scale (fun i => (w i)^2) A] i))
  simp only [Real.norm_eq_abs,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at hh
  have h := hh.trans (mul_le_mul hbound hprod (by positivity)
    (mul_nonneg (by norm_num) (WilsonKineticResponse.pairJetMajorant_nonneg _ _ _ _ _)))
  apply h.trans_eq
  unfold lengthWeightedMajorant
  dsimp only [S,w,L]
  ring

/-- Nonlocal reference pairs remain summable after exponential spatial localization. -/
lemma selected_pair_weighted_support_sum_le (n j : ℕ)
    (T : Finset (Plaquette 4 (doubleIndex n))) (a : RootIndex n → ℝ) (ha : ∀ i,0 ≤ a i)
    {η : ℝ} (hη : |η| ≤ factorDecayRate/256) :
    (∑ p∈T,∑ y : Site 4 (doubleIndex n),∑ z : Site 4 (doubleIndex n),
      lengthWeightedMajorant (4*|η|) j p y z 2*(∑ i∈pairRootSupport n p y z,a i)) ≤
        (6*Real.exp (factorDecayRate/8)*WilsonKineticResponse.pairResponseBudget 3)*
          (∑ i : RootIndex n,a i) :=
  selected_pair_support_sum_of_incidence n T (fun p y z => lengthWeightedMajorant (4*|η|) j p y z 2)
    (fun _ _ _ => lengthWeightedMajorant_nonneg _ _ _ _ _ _) a ha
    (fun e => lengthWeighted_incidence_le (doubleIndex n) j e 2 (by linarith only [hη]))

theorem pairEnergy_weighted_hessian_bound (n j : ℕ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (B A : Tangent n) (hB : ∀ i,‖B i‖ ≤ 1)
    {η : ℝ} (hη : |η| ≤ factorDecayRate/256) (o : RootIndex n) :
    |iteratedFDeriv ℝ 2 (pairEnergy n j V T) B
      ![A,scale (fun i => (referenceWeight η n o i)^2) A]| ≤
      (54*Real.exp (factorDecayRate/8)*WilsonKineticResponse.pairResponseBudget 3)*
        mass (scale (referenceWeight η n o) A) := by
  let w := referenceWeight η n o
  rw [iteratedFDeriv_pairEnergy]
  simp only [_root_.sum_apply]
  calc
    _ ≤ ∑ p∈T,∑ y : Site 4 (doubleIndex n),∑ z : Site 4 (doubleIndex n),
      |iteratedFDeriv ℝ 2 (fun X : Tangent n => WilsonKineticResponse.pairTerm j p y z (rootedChart n V X))
        B ![A,scale (fun i => (w i)^2) A]| :=
      (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun p _ =>
        (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun y _ => abs_sum_le_sum_abs _ _))))
    _ ≤ ∑ p∈T,∑ y : Site 4 (doubleIndex n),∑ z : Site 4 (doubleIndex n),
      (9*lengthWeightedMajorant (4*|η|) j p y z 2)*
        (∑ i∈pairRootSupport n p y z,‖scale w A i‖^2) :=
      Finset.sum_le_sum (fun p _ => Finset.sum_le_sum (fun y _ =>
        Finset.sum_le_sum (fun z _ => pairTerm_weighted_hessian_local n j V B A hB η o p y z)))
    _ = 9*(∑ p∈T,∑ y : Site 4 (doubleIndex n),∑ z : Site 4 (doubleIndex n),
      lengthWeightedMajorant (4*|η|) j p y z 2*(∑ i∈pairRootSupport n p y z,‖scale w A i‖^2)) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro z _
      ring
    _ ≤ 9*((6*Real.exp (factorDecayRate/8)*WilsonKineticResponse.pairResponseBudget 3)*
      (∑ i : RootIndex n,‖scale w A i‖^2)) :=
      mul_le_mul_of_nonneg_left (selected_pair_weighted_support_sum_le n j T (fun i => ‖scale w A i‖^2)
        (fun _ => sq_nonneg _) hη) (by norm_num)
    _ = _ := by unfold mass;ring

lemma referenceWeight_oscillation (n : ℕ) {η : ℝ} (hη : |η| ≤ centerRate)
    (o i k : RootIndex n) (hik : dist (origin n 0 i) (origin n 0 k) ≤ 4) :
    |referenceWeight η n o i-referenceWeight η n o k| ≤ (8*centerRate)*referenceWeight η n o k := by
  have h := exp_distance_oscillation (a := -η) (R := 4)
    (by simpa only [abs_neg] using (show |η| *(4:ℝ) ≤ 1 by linarith only [hη,centerRate_le]))
    (origin n 0 o) (origin n 0 i) (origin n 0 k) hik
  have hw : 0 ≤ referenceWeight η n o k := (localWeight_pos _ _ _).le
  simp only [abs_neg] at h
  apply h.trans
  change (2*|η| *4)*referenceWeight η n o k ≤ _
  exact mul_le_mul_of_nonneg_right (by linarith only [hη]) hw

def referenceWeightedHessianBudget : ℝ :=
  wilsonReserve*WilsonConditionalSources.sourceCurvatureBudget+
    54*Real.exp (factorDecayRate/8)*WilsonKineticResponse.pairResponseBudget 3

lemma referenceWeightedHessianBudget_pos : 0<referenceWeightedHessianBudget := by
  have hp : 0 ≤ WilsonKineticResponse.pairResponseBudget 3 := by
    unfold WilsonKineticResponse.pairResponseBudget
    positivity [WilsonKineticResponse.responseOrder_pos 3]
  unfold referenceWeightedHessianBudget
  exact add_pos_of_pos_of_nonneg (mul_pos wilsonReserve_pos WilsonConditionalSources.sourceCurvatureBudget_pos)
    (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) hp)

theorem reference_weighted_hessian_bound (n j : ℕ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (B A : Tangent n) (hB : ∀ i,‖B i‖ ≤ 1)
    {η : ℝ} (hηc : |η| ≤ centerRate) (hηg : |η| ≤ factorDecayRate/256) (o : RootIndex n) :
    |fderiv ℝ (fderiv ℝ (fun X : Tangent n => energy j T (rootedChart n V X))) B A
      (scale (fun i => (referenceWeight η n o i)^2) A)| ≤
      referenceWeightedHessianBudget*mass (scale (referenceWeight η n o) A) := by
  let w := referenceWeight η n o
  let C := scale (fun i => (w i)^2) A
  have hw := WilsonConditionalSources.selectedEnergy_weighted_hessian_bound n V T B A hB w
    (fun i => (localWeight_pos _ _ _).le) (referenceWeight_oscillation n hηc o)
  have hp := pairEnergy_weighted_hessian_bound n j V T B A hB hηg o
  have he (f : Tangent n → ℝ) :
      iteratedFDeriv ℝ 2 f B ![A,C]=fderiv ℝ (fderiv ℝ f) B A C := by
    simp only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
  change |fderiv ℝ (fderiv ℝ (fun X : Tangent n => energy j T (rootedChart n V X))) B A C| ≤ _
  rw [←he,energy_eq_wilson_add_pairs]
  have hc := WilsonConditionalSources.contDiff_selectedEnergy n V T
  have hpC := contDiff_pairEnergy n j V T
  change |iteratedFDeriv ℝ 2 ((fun X : Tangent n => wilsonReserve •
    WilsonConditionalSources.selectedEnergy n V T X)+pairEnergy n j V T) B ![A,C]| ≤ _
  rw [iteratedFDeriv_add_apply ((hc.const_smul wilsonReserve).of_le (by simp)).contDiffAt
    (hpC.of_le (by simp)).contDiffAt,iteratedFDeriv_const_smul_apply' (hc.of_le (by simp)).contDiffAt]
  simp only [ContinuousMultilinearMap.add_apply,ContinuousMultilinearMap.smul_apply,smul_eq_mul]
  calc
    _ ≤ |wilsonReserve*iteratedFDeriv ℝ 2 (WilsonConditionalSources.selectedEnergy n V T) B ![A,C]|+
      |iteratedFDeriv ℝ 2 (pairEnergy n j V T) B ![A,C]| := abs_add_le _ _
    _ ≤ wilsonReserve*(WilsonConditionalSources.sourceCurvatureBudget*mass (scale w A))+
      (54*Real.exp (factorDecayRate/8)*WilsonKineticResponse.pairResponseBudget 3)*mass (scale w A) := by
      rw [abs_mul,abs_of_pos wilsonReserve_pos,he]
      exact add_le_add (mul_le_mul_of_nonneg_left hw wilsonReserve_pos.le) hp
    _ = _ := by unfold referenceWeightedHessianBudget;ring

private lemma centerGap_le_one : centerGap ≤ 1 := by
  have hden : 0<Real.pi^2*65544 := by positivity [Real.pi_pos]
  have he : centerGap=1/(Real.pi^2*65544) := by
    norm_num [centerGap,kineticRate]
    ring
  rw [he]
  apply (div_le_one hden).mpr
  have hp := Real.two_le_pi
  nlinarith only [hp]

lemma referenceWeightedHessianBudget_le : referenceWeightedHessianBudget ≤ 3*referenceHessianBudget := by
  have hA : WilsonConditionalSources.sourceCurvatureBudget ≤ 9649 := by
    unfold WilsonConditionalSources.sourceCurvatureBudget
    nlinarith only [centerRate_budget,centerGap_le_one]
  have he : Real.exp (factorDecayRate/8) ≤ 3 :=
    (Real.exp_le_exp.mpr (by linarith only [WilsonKineticCalibration.factorDecayRate_le_one])).trans Real.exp_one_lt_three.le
  have hp : 0 ≤ WilsonKineticResponse.pairResponseBudget 3 := by
    unfold WilsonKineticResponse.pairResponseBudget
    positivity [WilsonKineticResponse.responseOrder_pos 3]
  have h1 := mul_le_mul_of_nonneg_left hA wilsonReserve_pos.le
  have h2 := mul_le_mul_of_nonneg_right he (mul_nonneg (by norm_num : (0:ℝ) ≤ 54) hp)
  unfold referenceWeightedHessianBudget referenceHessianBudget
  nlinarith only [h1,h2,wilsonReserve_pos]

/-- The same frozen rate also pays the spatial localization cost. -/
theorem frozen_rate_weighted_hessian_budget :
    WilsonKineticResponse.sourceRate*referenceWeightedHessianBudget ≤ centerGap/4 := by
  have h1 := mul_le_mul_of_nonneg_left referenceWeightedHessianBudget_le WilsonKineticResponse.sourceRate_pos.le
  have h2 := rate_budget_small
  have h3 := centerGap_lower
  nlinarith only [h1,h2,h3]

/-- Spatially localized coercivity under the actual fixed reference tilt.
All interactions remain explicit; no generated-law premise is inferred. -/
theorem referenceSourceHamiltonian_weighted_hessian (n j : ℕ) {α β p t η : ℝ}
    (hα4 : 4 ≤ α) (hα8 : α ≤ 8) (hp : 0 ≤ p) (hβ : 1 ≤ β)
    (hlarge : thermalThreshold 4 p ≤ β) (ht0 : 0 ≤ t)
    (ht : t ≤ WilsonKineticResponse.sourceRate)
    (hηc : |η| ≤ centerRate) (hηg : |η| ≤ factorDecayRate/256)
    (V : Field n) (B A : Tangent n) (hB : ∀ i,‖B i‖ ≤ calibratedRadius)
    (hV : ∀ q : Plaquette 4 n,
      ‖quaternion (holonomy (fun i => V (linkAt q i)))-1‖ ≤ p/Real.sqrt β)
    (T : Finset (Plaquette 4 (doubleIndex n))) (o : RootIndex n) :
    (β*centerGap/4)*mass (scale (referenceWeight η n o) A) ≤
      fderiv ℝ (fderiv ℝ (referenceSourceHamiltonian n j β α V T t)) B A
        (scale (fun i => (referenceWeight η n o i)^2) A) := by
  rw [referenceSourceHamiltonian_hessian n j β α V T t B A _ hB]
  let w := referenceWeight η n o
  have hw : ∀ i,0 ≤ w i := fun i => (localWeight_pos _ _ _).le
  have hosc := referenceWeight_oscillation n hηc o
  have hbase := hamiltonian_mixed_hessian n hα4 hα8 hp hβ hlarge V B A hB hV w hw hosc
  have hE := (abs_le.mp (reference_weighted_hessian_bound n j V T B A
    (fun i => (hB i).trans ((min_le_left _ _).trans (by norm_num))) hηc hηg o)).2
  have htB := (mul_le_mul_of_nonneg_right ht referenceWeightedHessianBudget_pos.le).trans frozen_rate_weighted_hessian_budget
  have hβ0 : 0 ≤ β := by linarith only [hβ]
  have hloss := mul_le_mul_of_nonneg_left hE (mul_nonneg ht0 hβ0)
  have hm : 0 ≤ mass (scale w A) := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hc := mul_le_mul_of_nonneg_right htB (mul_nonneg hβ0 hm)
  nlinarith only [hbase,hloss,hc]


open SU2WilsonAveragedKernel

lemma basedChord_reference_bound (n : ℕ) (V : Field n) {θ : ℝ} (hθ : 0≤θ)
    (hV : ∀ p : Plaquette 4 n,‖quaternion (holonomy (fun i => V (linkAt p i)))-1‖≤θ)
    (x : Site 4 (doubleIndex n)) (p : Plaquette 4 (doubleIndex n)) :
    ‖WilsonKineticCompletion.chord (basedPlaquette (rootedChart n V 0) x p)‖≤θ := by
  rw [rootedChart_zero,basedPlaquette,WilsonKineticCompletion.conjugate_chord,(frame _ _).norm_map]
  exact fine_reference_chord V hθ hV p

lemma pairTerm_force_bound (n j : ℕ) (V : Field n) {θ : ℝ} (hθ : 0≤θ)
    (hV : ∀ p : Plaquette 4 n,‖quaternion (holonomy (fun i => V (linkAt p i)))-1‖≤θ)
    (p : Plaquette 4 (doubleIndex n)) (y z : Site 4 (doubleIndex n)) (C : Tangent n) :
    |fderiv ℝ (fun X : Tangent n => WilsonKineticResponse.pairTerm j p y z (rootedChart n V X)) 0 C|≤
      3*θ*WilsonKineticResponse.pairJetMajorant j p y z 1*‖C‖ := by
  let f := fun X : Tangent n => WilsonKineticCompletion.chord (basedPlaquette (rootedChart n V X) p.1 (y,p.2))
  let g := fun X : Tangent n => WilsonKineticCompletion.chord (basedPlaquette (rootedChart n V X) p.1 (z,p.2))
  let a : ℝ := 2*(connectorLength p.1 y:ℝ)+4
  let b : ℝ := 2*(connectorLength p.1 z:ℝ)+4
  have ha : 0≤a := by dsimp [a];positivity
  have hb : 0≤b := by dsimp [b];positivity
  have hf := (contDiff_basedChord n V p.1 (y,p.2)).differentiable (by simp)
  have hg := (contDiff_basedChord n V p.1 (z,p.2)).differentiable (by simp)
  have hf0 : ‖f 0‖≤θ := basedChord_reference_bound n V hθ hV _ _
  have hg0 : ‖g 0‖≤θ := basedChord_reference_bound n V hθ hV _ _
  have hdf : ‖fderiv ℝ f 0 C‖≤(6*a)*‖C‖ := by
    have hh := basedChord_response n V 0 (by simp) p.1 (y,p.2) 1
    simp only [norm_iteratedFDeriv_one,pow_one] at hh
    have hbnd : ‖fderiv ℝ f 0‖≤6*a := by
      dsimp only [f,a]
      nlinarith only [hh]
    exact ((fderiv ℝ f 0).le_opNorm C).trans (mul_le_mul_of_nonneg_right hbnd (norm_nonneg _))
  have hdg : ‖fderiv ℝ g 0 C‖≤(6*b)*‖C‖ := by
    have hh := basedChord_response n V 0 (by simp) p.1 (z,p.2) 1
    simp only [norm_iteratedFDeriv_one,pow_one] at hh
    have hbnd : ‖fderiv ℝ g 0‖≤6*b := by
      dsimp only [g,b]
      nlinarith only [hh]
    exact ((fderiv ℝ g 0).le_opNorm C).trans (mul_le_mul_of_nonneg_right hbnd (norm_nonneg _))
  have hi : |fderiv ℝ (fun X : Tangent n => ⟪f X,g X⟫_ℝ) 0 C|≤6*θ*(a+b)*‖C‖ := by
    rw [fderiv_inner_apply ℝ (hf.differentiableAt) (hg.differentiableAt)]
    apply (abs_add_le _ _).trans
    have h1 := (abs_real_inner_le_norm (f 0) (fderiv ℝ g 0 C)).trans
      (mul_le_mul hf0 hdg (norm_nonneg _) hθ)
    have h2 := (abs_real_inner_le_norm (fderiv ℝ f 0 C) (g 0)).trans
      (mul_le_mul hdf hg0 (norm_nonneg _) (by positivity))
    nlinarith only [h1,h2]
  change |fderiv ℝ (fun X : Tangent n => ((1/2:ℝ)*WilsonKineticResponse.pairCoefficient j p y z)*⟪f X,g X⟫_ℝ) 0 C|≤_
  rw [fderiv_const_mul ((hf.differentiableAt).inner ℝ (hg.differentiableAt)),ContinuousLinearMap.smul_apply,
    smul_eq_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  have hh := mul_le_mul
    (mul_le_mul_of_nonneg_left (WilsonKineticResponse.abs_pairCoefficient_le j p y z) (by norm_num : (0:ℝ)≤1/2))
    hi (abs_nonneg _) (by positivity)
  apply hh.trans
  unfold WilsonKineticResponse.pairJetMajorant
  rw [pow_one]
  dsimp only [a,b] at *
  nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg hθ (norm_nonneg (factorKernel (doubleIndex n) j p.2.1.1 p.2.1.2 p.1 y)))
    (norm_nonneg (factorKernel (doubleIndex n) j p.2.1.1 p.2.1.2 p.1 z)))
    (mul_nonneg (add_nonneg ha hb) (norm_nonneg C))]

lemma pairTerm_force_local (n j : ℕ) (V : Field n) {θ : ℝ} (hθ : 0≤θ)
    (hV : ∀ p : Plaquette 4 n,‖quaternion (holonomy (fun i => V (linkAt p i)))-1‖≤θ)
    (p : Plaquette 4 (doubleIndex n)) (y z : Site 4 (doubleIndex n)) (C : Tangent n) :
    |fderiv ℝ (fun X : Tangent n => WilsonKineticResponse.pairTerm j p y z (rootedChart n V X)) 0 C|≤
      3*θ*WilsonKineticResponse.pairJetMajorant j p y z 1*(∑ i∈pairRootSupport n p y z,‖C i‖) := by
  let P := projectSupport n (pairRootSupport n p y z)
  let F := fun X : Tangent n => WilsonKineticResponse.pairTerm j p y z (rootedChart n V X)
  have he : F=F ∘ P := by
    funext X
    apply pairTerm_root_depends n j V p y z
    intro i hi
    change X i=projectSupport n (pairRootSupport n p y z) X i
    simp only [projectSupport_apply,hi,ite_true]
  have hd : fderiv ℝ F 0 C=fderiv ℝ F 0 (P C) := by
    have hh := P.iteratedFDeriv_comp_right (contDiff_pairTerm n j V p y z) 0 (i := 1) (by simp)
    rw [←he] at hh
    have h := congrArg (fun L : (Tangent n) [×1]→L[ℝ] ℝ => L ![C]) hh
    simpa only [ContinuousMultilinearMap.compContinuousLinearMap_apply,iteratedFDeriv_one_apply,
      Matrix.cons_val_zero,P.map_zero] using h
  change |fderiv ℝ F 0 C|≤_
  rw [hd]
  exact (pairTerm_force_bound n j V hθ hV p y z (P C)).trans
    (mul_le_mul_of_nonneg_left (projectSupport_norm n (pairRootSupport n p y z) C)
      (by positivity [WilsonKineticResponse.pairJetMajorant_nonneg j p y z 1]))

lemma pairEnergy_force_bound (n j : ℕ) (V : Field n) {θ : ℝ} (hθ : 0≤θ)
    (hV : ∀ p : Plaquette 4 n,‖quaternion (holonomy (fun i => V (linkAt p i)))-1‖≤θ)
    (T : Finset (Plaquette 4 (doubleIndex n))) (C : Tangent n) :
    |fderiv ℝ (pairEnergy n j V T) 0 C|≤
      (18*WilsonKineticResponse.pairResponseBudget 2)*θ*(∑ i,‖C i‖) := by
  have hh := congrArg (fun L : (Tangent n) [×1]→L[ℝ] ℝ => L ![C])
    (iteratedFDeriv_pairEnergy n j V T 0 1)
  simp only [_root_.sum_apply,iteratedFDeriv_one_apply,Matrix.cons_val_zero] at hh
  rw [hh]
  calc
    _ ≤ ∑ p∈T,∑ y : Site 4 (doubleIndex n),∑ z : Site 4 (doubleIndex n),
      |fderiv ℝ (fun X : Tangent n => WilsonKineticResponse.pairTerm j p y z (rootedChart n V X)) 0 C| :=
      (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun p _ =>
        (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun y _ => abs_sum_le_sum_abs _ _))))
    _ ≤ ∑ p∈T,∑ y : Site 4 (doubleIndex n),∑ z : Site 4 (doubleIndex n),
      3*θ*WilsonKineticResponse.pairJetMajorant j p y z 1*(∑ i∈pairRootSupport n p y z,‖C i‖) :=
      Finset.sum_le_sum (fun p _ => Finset.sum_le_sum (fun y _ =>
        Finset.sum_le_sum (fun z _ => pairTerm_force_local n j V hθ hV p y z C)))
    _ = (3*θ)*(∑ p∈T,∑ y : Site 4 (doubleIndex n),∑ z : Site 4 (doubleIndex n),
      WilsonKineticResponse.pairJetMajorant j p y z 1*(∑ i∈pairRootSupport n p y z,‖C i‖)) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro z _
      ring
    _ ≤ (3*θ)*((6*WilsonKineticResponse.pairResponseBudget 2)*(∑ i,‖C i‖)) :=
      mul_le_mul_of_nonneg_left
        (selected_pair_support_sum_of_incidence n T
          (fun p y z => WilsonKineticResponse.pairJetMajorant j p y z 1)
          (fun p y z => WilsonKineticResponse.pairJetMajorant_nonneg j p y z 1)
          (fun i => ‖C i‖) (fun i => norm_nonneg _)
          (fun e => pair_incidence_le (doubleIndex n) j e 1)) (mul_nonneg (by norm_num) hθ)
    _ = _ := by ring


open SU2WilsonAveragedKernel

lemma pairRootSupport_card_le (n : ℕ) (p : Plaquette 4 (doubleIndex n))
    (y z : Site 4 (doubleIndex n)) :
    (pairRootSupport n p y z).card≤(pairEdges p y z).card := by
  apply (Finset.card_biUnion_le).trans
  calc
    (∑ e∈pairEdges p y z,(rootSupport n e).card)≤∑ _e∈pairEdges p y z,1 :=
      Finset.sum_le_sum (fun e _ => card_rootSupport_le n e)
    _ = _ := by simp

lemma pairTerm_third_local (n j : ℕ) (V : Field n) (B A C : Tangent n)
    (hB : ∀ i,‖B i‖≤1) (p : Plaquette 4 (doubleIndex n)) (y z : Site 4 (doubleIndex n)) :
    |iteratedFDeriv ℝ 3 (fun X : Tangent n =>
      WilsonKineticResponse.pairTerm j p y z (rootedChart n V X)) B ![A,A,C]|≤
        27*WilsonKineticResponse.pairJetMajorant j p y z 3*
          (∑ i∈pairRootSupport n p y z,‖A i‖^2)*(∑ i∈pairRootSupport n p y z,‖C i‖) := by
  let S := pairRootSupport n p y z
  let P := projectSupport n S
  let F := fun X : Tangent n => WilsonKineticResponse.pairTerm j p y z (rootedChart n V X)
  have he : F=F ∘ P := by
    funext X
    apply pairTerm_root_depends n j V p y z
    intro i hi
    change i∈S at hi
    change X i=projectSupport n S X i
    simp only [projectSupport_apply,hi,ite_true]
  have hd : iteratedFDeriv ℝ 3 F B=
      (iteratedFDeriv ℝ 3 F (P B)).compContinuousLinearMap (fun _ => P) := by
    calc
      _ = iteratedFDeriv ℝ 3 (F ∘ P) B := congrArg (fun f => iteratedFDeriv ℝ 3 f B) he
      _ = _ := P.iteratedFDeriv_comp_right (contDiff_pairTerm n j V p y z) B (by simp)
  have hPB (i : RootIndex n) : ‖P B i‖≤1 := by
    dsimp only [P]
    rw [projectSupport_apply]
    split_ifs
    · exact hB i
    · norm_num
  have hbound := pairTerm_response n j V (P B) hPB p y z 3
  norm_num only [show (3:ℝ)^3=27 by norm_num] at hbound
  change |iteratedFDeriv ℝ 3 F B ![A,A,C]|≤_
  rw [hd,ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hh := (iteratedFDeriv ℝ 3 F (P B)).le_opNorm (fun i : Fin 3 => P (![A,A,C] i))
  simp only [Real.norm_eq_abs,Fin.prod_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two] at hh
  have hp : ‖P A‖*‖P A‖≤∑ i∈S,‖A i‖^2 := by
    simpa only [←sq] using projectSupport_square n S A
  have hc : ‖P C‖≤∑ i∈S,‖C i‖ := projectSupport_norm n S C
  have hprod : ‖P A‖*‖P A‖*‖P C‖≤(∑ i∈S,‖A i‖^2)*(∑ i∈S,‖C i‖) := by
    exact mul_le_mul hp hc (norm_nonneg _) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  exact hh.trans ((mul_le_mul hbound hprod (by positivity)
    (mul_nonneg (by norm_num) (WilsonKineticResponse.pairJetMajorant_nonneg _ _ _ _ _))).trans_eq (by ring))

lemma pairTerm_score_remainder_local (n j : ℕ) (V : Field n) (b X C : Tangent n)
    (hb : ∀ i,‖b i‖≤1) (hX : ∀ i,‖X i‖≤1)
    (p : Plaquette 4 (doubleIndex n)) (y z : Site 4 (doubleIndex n)) :
    |fderiv ℝ (fun A : Tangent n => WilsonKineticResponse.pairTerm j p y z (rootedChart n V A)) X C-
      fderiv ℝ (fun A : Tangent n => WilsonKineticResponse.pairTerm j p y z (rootedChart n V A)) b C-
      fderiv ℝ (fderiv ℝ (fun A : Tangent n => WilsonKineticResponse.pairTerm j p y z (rootedChart n V A))) b (X-b) C|≤
        27*WilsonKineticResponse.pairJetMajorant j p y z 3*
          (∑ i∈pairRootSupport n p y z,‖X i-b i‖^2)*(∑ i∈pairRootSupport n p y z,‖C i‖) := by
  have hseg (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (i : RootIndex n) : ‖(b+t • (X-b)) i‖≤1 :=
    Mettapedia.ProbabilityTheory.LogConcave.norm_affine_segment_le (hb i) (hX i) ht
  have hh := score_taylor_remainder_le
    (fun A : Tangent n => WilsonKineticResponse.pairTerm j p y z (rootedChart n V A)) b (X-b) C
    (K := 27*WilsonKineticResponse.pairJetMajorant j p y z 3*
      (∑ i∈pairRootSupport n p y z,‖X i-b i‖^2)*(∑ i∈pairRootSupport n p y z,‖C i‖))
    (by positivity [WilsonKineticResponse.pairJetMajorant_nonneg j p y z 3])
    (fun t ht => ((contDiff_pairTerm n j V p y z).of_le (by simp : (3:ℕ∞ω)≤ω)).contDiffAt)
    (fun t ht => by simpa only [Pi.sub_apply] using pairTerm_third_local n j V _ (X-b) C (hseg t ht) p y z)
  simpa only [add_sub_cancel] using hh


private lemma pairResponseBudget_two_le_three :
    WilsonKineticResponse.pairResponseBudget 2≤WilsonKineticResponse.pairResponseBudget 3 := by
  have ha0 : 0<factorDecayRate/32 := div_pos factorDecayRate_pos (by norm_num)
  have ha1 : factorDecayRate/32≤1 := by linarith only [WilsonKineticCalibration.factorDecayRate_le_one]
  have hh := mul_le_mul_of_nonneg_left ha1 (sq_nonneg (factorDecayRate/32))
  have ho : WilsonKineticResponse.responseOrder 2≤WilsonKineticResponse.responseOrder 3 := by
    unfold WilsonKineticResponse.responseOrder
    norm_num only [Nat.factorial,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,mul_one]
    apply (div_le_div_iff₀ (pow_pos ha0 2) (pow_pos ha0 3)).mpr
    nlinarith only [hh,sq_nonneg (factorDecayRate/32)]
  unfold WilsonKineticResponse.pairResponseBudget
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ho (by positivity)) (sq_nonneg _)

def referenceForceBudget : ℝ := 18*wilsonReserve+18*WilsonKineticResponse.pairResponseBudget 2

lemma referenceForceBudget_le : referenceForceBudget≤referenceHessianBudget := by
  have hp : 0≤WilsonKineticResponse.pairResponseBudget 3 := by
    unfold WilsonKineticResponse.pairResponseBudget
    positivity [WilsonKineticResponse.responseOrder_pos 3]
  unfold referenceForceBudget referenceHessianBudget
  nlinarith only [pairResponseBudget_two_le_three,hp,wilsonReserve_pos]

/-- The selected positive-reference force is proportional to retained
curvature, with no volume factor or exclusion of path intersections. -/
theorem reference_force_bound (n j : ℕ) (V : Field n) {θ : ℝ} (hθ : 0≤θ)
    (hV : ∀ p : Plaquette 4 n,‖quaternion (holonomy (fun i => V (linkAt p i)))-1‖≤θ)
    (T : Finset (Plaquette 4 (doubleIndex n))) (C : Tangent n) :
    |fderiv ℝ (fun X : Tangent n => energy j T (rootedChart n V X)) 0 C|≤
      referenceForceBudget*θ*(∑ i,‖C i‖) := by
  rw [energy_eq_wilson_add_pairs]
  have hw := (WilsonConditionalSources.contDiff_selectedEnergy n V T).differentiable (by simp)
  have hp := (contDiff_pairEnergy n j V T).differentiable (by simp)
  rw [fderiv_add ((hw.const_mul wilsonReserve).differentiableAt) hp.differentiableAt,
    fderiv_const_mul hw.differentiableAt,_root_.add_apply,_root_.smul_apply,smul_eq_mul]
  apply (abs_add_le _ _).trans
  have h1 := mul_le_mul_of_nonneg_left
    (WilsonConditionalSources.selectedEnergy_force_bound n V hθ hV T C) wilsonReserve_pos.le
  rw [←abs_of_pos wilsonReserve_pos,←abs_mul,abs_of_pos wilsonReserve_pos] at h1
  have h2 := pairEnergy_force_bound n j V hθ hV T C
  unfold referenceForceBudget
  nlinarith only [h1,h2]

lemma contDiffAt_referenceSourceHamiltonian (n j : ℕ) (β α : ℝ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (t : ℝ) (B : Tangent n)
    {r : ℝ} (hr : 0≤r) (hrsmall : r≤1/66) (hB : ∀ i,‖B i‖≤r) :
    ContDiffAt ℝ 2 (referenceSourceHamiltonian n j β α V T t) B :=
  (contDiffAt_hamiltonian n β α V B hr hrsmall hB).sub
    (((contDiff_energy n j V T).of_le (by simp : (2:ℕ∞ω)≤ω)).contDiffAt.const_smul (t*β))

lemma contDiffAt_referenceSourceHamiltonian_three (n j : ℕ) (β α : ℝ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (t : ℝ) (B : Tangent n)
    (hB : ∀ i,‖B i‖<Real.pi) : ContDiffAt ℝ 3 (referenceSourceHamiltonian n j β α V T t) B :=
  (WilsonConditionalThird.contDiffAt_hamiltonian_three n β α V B hB).sub
    (((contDiff_energy n j V T).of_le (by simp : (3:ℕ∞ω)≤ω)).contDiffAt.const_smul (t*β))

lemma referenceSourceHamiltonian_fderiv (n j : ℕ) (β α : ℝ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (t : ℝ) (B C : Tangent n)
    (hB : ∀ i,‖B i‖≤calibratedRadius) :
    fderiv ℝ (referenceSourceHamiltonian n j β α V T t) B C=
      fderiv ℝ (hamiltonian n β α V) B C-
      t*β*fderiv ℝ (fun X : Tangent n => energy j T (rootedChart n V X)) B C := by
  have hH := (contDiffAt_hamiltonian n β α V B calibratedRadius_pos.le (min_le_left _ _) hB).differentiableAt (by norm_num)
  have hE := (contDiff_energy n j V T).differentiable (by simp)
  have hh := hH.hasFDerivAt.sub (hE.differentiableAt.hasFDerivAt.const_mul (t*β))
  exact congrArg (fun L : Tangent n →L[ℝ] ℝ => L C) hh.fderiv

/-- The frozen reference tilt retains a curvature-small force at the
canonical lift; this is uniform in reference depth and source anchors. -/
theorem referenceSourceHamiltonian_force_bound (n j : ℕ) {β α t θ : ℝ}
    (hβ : 0≤β) (hα : 0≤α) (ht0 : 0≤t) (ht : t≤WilsonKineticResponse.sourceRate)
    (hθ : 0≤θ) (V : Field n)
    (hV : ∀ p : Plaquette 4 n,‖quaternion (holonomy (fun i => V (linkAt p i)))-1‖≤θ)
    (T : Finset (Plaquette 4 (doubleIndex n))) (C : Tangent n) :
    |fderiv ℝ (referenceSourceHamiltonian n j β α V T t) 0 C|≤36*β*θ*(∑ i,‖C i‖) := by
  rw [referenceSourceHamiltonian_fderiv n j β α V T t 0 C (by simp [calibratedRadius_pos.le])]
  have htB : t*referenceForceBudget≤1 := by
    have h := (mul_le_mul_of_nonneg_right ht referenceHessianBudget_pos.le).trans frozen_rate_hessian_budget
    have he := mul_le_mul_of_nonneg_left referenceForceBudget_le ht0
    have hg : centerGap≤1 := centerGap_le_one
    nlinarith only [h,he,hg]
  have hE := mul_le_mul_of_nonneg_left (reference_force_bound n j V hθ hV T C) (mul_nonneg ht0 hβ)
  have hH := logHamiltonian_force_bound n hβ hα hθ V hV C
  have hs : 0≤∑ i,‖C i‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hterm : |t*β*fderiv ℝ (fun X : Tangent n => energy j T (rootedChart n V X)) 0 C|≤
      t*β*(referenceForceBudget*θ*(∑ i,‖C i‖)) := by
    rw [abs_mul,abs_mul,abs_of_nonneg ht0,abs_of_nonneg hβ]
    exact hE
  have hl := mul_le_mul_of_nonneg_right htB (mul_nonneg hβ (mul_nonneg hθ hs))
  exact ((abs_sub _ _).trans (add_le_add hH hterm)).trans (by
    have hp : 0≤β*(θ*(∑ i,‖C i‖)) := mul_nonneg hβ (mul_nonneg hθ hs)
    nlinarith only [hl,hp])


/-- Local squared-fluctuation response form of the selected ordered
reference pairs. The exact path supports are kept in the definition. -/
def pairQuadraticForm (n j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n)))
    (k : ℕ) (A C : Tangent n) : ℝ :=
  ∑ p∈T,∑ y : Site 4 (doubleIndex n),∑ z : Site 4 (doubleIndex n),
    WilsonKineticResponse.pairJetMajorant j p y z k*
      (∑ i∈pairRootSupport n p y z,‖A i‖^2)*(∑ i∈pairRootSupport n p y z,‖C i‖)

lemma pairQuadraticForm_nonneg (n j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n)))
    (k : ℕ) (A C : Tangent n) : 0≤pairQuadraticForm n j T k A C := by
  unfold pairQuadraticForm
  exact Finset.sum_nonneg (fun p _ => Finset.sum_nonneg (fun y _ => Finset.sum_nonneg (fun z _ =>
    mul_nonneg (mul_nonneg (WilsonKineticResponse.pairJetMajorant_nonneg j p y z k)
      (Finset.sum_nonneg (fun _ _ => sq_nonneg _))) (Finset.sum_nonneg (fun _ _ => norm_nonneg _)))))

lemma pairEnergy_third_local (n j : ℕ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (B A C : Tangent n) (hB : ∀ i,‖B i‖≤1) :
    |iteratedFDeriv ℝ 3 (pairEnergy n j V T) B ![A,A,C]|≤27*pairQuadraticForm n j T 3 A C := by
  rw [iteratedFDeriv_pairEnergy]
  simp only [_root_.sum_apply]
  calc
    _ ≤ ∑ p∈T,∑ y : Site 4 (doubleIndex n),∑ z : Site 4 (doubleIndex n),
      |iteratedFDeriv ℝ 3 (fun X : Tangent n => WilsonKineticResponse.pairTerm j p y z (rootedChart n V X)) B ![A,A,C]| :=
      (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun p _ =>
        (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun y _ => abs_sum_le_sum_abs _ _))))
    _ ≤ ∑ p∈T,∑ y : Site 4 (doubleIndex n),∑ z : Site 4 (doubleIndex n),
      27*WilsonKineticResponse.pairJetMajorant j p y z 3*
        (∑ i∈pairRootSupport n p y z,‖A i‖^2)*(∑ i∈pairRootSupport n p y z,‖C i‖) :=
      Finset.sum_le_sum (fun p _ => Finset.sum_le_sum (fun y _ =>
        Finset.sum_le_sum (fun z _ => pairTerm_third_local n j V B A C hB p y z)))
    _ = _ := by
      unfold pairQuadraticForm
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      ring

lemma referenceSourceHamiltonian_eq_wilsonSource_sub_pairs (n j : ℕ) (β α : ℝ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (t : ℝ) :
    referenceSourceHamiltonian n j β α V T t=
      (WilsonConditionalSources.sourceHamiltonian n β α V T (t*wilsonReserve))-
        (fun X : Tangent n => (t*β) • pairEnergy n j V T X) := by
  funext X
  unfold referenceSourceHamiltonian WilsonConditionalSources.sourceHamiltonian
  have hh := congrFun (energy_eq_wilson_add_pairs n j V T) X
  change energy j T (rootedChart n V X)=_ at hh
  rw [hh]
  change hamiltonian n β α V X-t*β*(wilsonReserve*WilsonConditionalSources.selectedEnergy n V T X+pairEnergy n j V T X)=
    (hamiltonian n β α V X-(t*wilsonReserve)*β*WilsonConditionalSources.selectedEnergy n V T X)-t*β*pairEnergy n j V T X
  ring

/-- True ordered third responses under the frozen positive-reference
source, including the local Wilson, kernel and Haar contacts and the
explicit nonlocal path-pair remainder. -/
theorem referenceSourceHamiltonian_third_local (n j : ℕ) {α β t : ℝ}
    (hα0 : 0≤α) (hα8 : α≤8) (hβ : 1≤β) (ht0 : 0≤t) (ht : t≤WilsonKineticResponse.sourceRate)
    (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n))) (B A C : Tangent n)
    (hB : ∀ i,‖B i‖≤(1/66:ℝ)) :
    |iteratedFDeriv ℝ 3 (referenceSourceHamiltonian n j β α V T t) B ![A,A,C]|≤
      (2*β*factorThirdBudget)*(∑ f : FactorIndex n 0,
        (∑ i∈factorSupport n 0 f,‖A i‖^2)*(∑ i∈factorSupport n 0 f,‖C i‖))+
      (2048*Real.exp 3)*(∑ i : RootIndex n,‖A i‖^2*‖C i‖)+
      (27*t*β)*pairQuadraticForm n j T 3 A C := by
  have ht1 : t≤1 := ht.trans (WilsonKineticResponse.sourceRate_le_seed.trans (by norm_num))
  have hreserve : wilsonReserve≤1 := by norm_num [wilsonReserve]
  have hbase := WilsonConditionalSources.sourceHamiltonian_third_local n hα0 hα8 hβ
    (mul_nonneg ht0 wilsonReserve_pos.le)
    ((mul_le_mul_of_nonneg_left hreserve ht0).trans (by simpa only [mul_one] using ht1))
    V T B A C hB
  have hp := pairEnergy_third_local n j V T B A C (fun i => (hB i).trans (by norm_num))
  have hH := WilsonConditionalSources.contDiffAt_sourceHamiltonian_three n β α V T (t*wilsonReserve) B
    (fun i => (hB i).trans_lt (by linarith [Real.two_le_pi]))
  have hP := ((contDiff_pairEnergy n j V T).of_le (by simp : (3:ℕ∞ω)≤ω)).contDiffAt (x := B)
  rw [referenceSourceHamiltonian_eq_wilsonSource_sub_pairs,
    iteratedFDeriv_sub_apply hH (hP.const_smul (t*β)),iteratedFDeriv_const_smul_apply' hP]
  simp only [_root_.sub_apply,_root_.smul_apply,smul_eq_mul]
  have hβ0 : 0≤β := by linarith only [hβ]
  have hmul := mul_le_mul_of_nonneg_left hp (mul_nonneg ht0 hβ0)
  have hterm : |t*β*iteratedFDeriv ℝ 3 (pairEnergy n j V T) B ![A,A,C]|≤
      (27*t*β)*pairQuadraticForm n j T 3 A C := by
    rw [abs_mul,abs_mul,abs_of_nonneg ht0,abs_of_nonneg hβ0]
    exact hmul.trans_eq (by ring)
  exact (abs_sub _ _).trans (add_le_add hbase hterm)

lemma reference_source_score_remainder_local (n j : ℕ) {α β t : ℝ}
    (hα0 : 0≤α) (hα8 : α≤8) (hβ : 1≤β) (ht0 : 0≤t) (ht : t≤WilsonKineticResponse.sourceRate)
    (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n))) (b X C : Tangent n)
    (hb : ∀ i,‖b i‖≤(1/66:ℝ)) (hX : ∀ i,‖X i‖≤(1/66:ℝ)) :
    |fderiv ℝ (referenceSourceHamiltonian n j β α V T t) X C-
      fderiv ℝ (referenceSourceHamiltonian n j β α V T t) b C-
      fderiv ℝ (fderiv ℝ (referenceSourceHamiltonian n j β α V T t)) b (X-b) C|≤
      (2*β*factorThirdBudget)*(∑ f : FactorIndex n 0,
        (∑ i∈factorSupport n 0 f,‖X i-b i‖^2)*(∑ i∈factorSupport n 0 f,‖C i‖))+
      (2048*Real.exp 3)*(∑ i : RootIndex n,‖X i-b i‖^2*‖C i‖)+
      (27*t*β)*pairQuadraticForm n j T 3 (X-b) C := by
  have hseg (u : ℝ) (hu : u∈Icc (0:ℝ) 1) (i : RootIndex n) : ‖(b+u • (X-b)) i‖≤(1/66:ℝ) :=
    Mettapedia.ProbabilityTheory.LogConcave.norm_affine_segment_le (hb i) (hX i) hu
  have hβ0 : 0≤β := by linarith only [hβ]
  have hK : 0≤(2*β*factorThirdBudget)*(∑ f : FactorIndex n 0,
      (∑ i∈factorSupport n 0 f,‖X i-b i‖^2)*(∑ i∈factorSupport n 0 f,‖C i‖))+
      (2048*Real.exp 3)*(∑ i : RootIndex n,‖X i-b i‖^2*‖C i‖)+
      (27*t*β)*pairQuadraticForm n j T 3 (X-b) C := by
    positivity [factorThirdBudget_pos,pairQuadraticForm_nonneg n j T 3 (X-b) C]
  have hh := score_taylor_remainder_le (referenceSourceHamiltonian n j β α V T t) b (X-b) C hK
    (fun u hu => contDiffAt_referenceSourceHamiltonian_three n j β α V T t _
      (fun i => (hseg u hu i).trans_lt (by linarith [Real.two_le_pi])))
    (fun u hu => by simpa only [Pi.sub_apply] using
      referenceSourceHamiltonian_third_local n j hα0 hα8 hβ ht0 ht V T _ (X-b) C (hseg u hu))
  simpa only [add_sub_cancel] using hh

def pairSquareForm (n j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n))) (k : ℕ) (A : Tangent n) : ℝ :=
  ∑ p∈T,∑ y : Site 4 (doubleIndex n),∑ z : Site 4 (doubleIndex n),
    WilsonKineticResponse.pairJetMajorant j p y z k*(∑ i∈pairRootSupport n p y z,‖A i‖^2)

lemma pairSquareForm_nonneg (n j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n))) (k : ℕ) (A : Tangent n) :
    0≤pairSquareForm n j T k A := by
  unfold pairSquareForm
  exact Finset.sum_nonneg (fun p _ => Finset.sum_nonneg (fun y _ => Finset.sum_nonneg (fun z _ =>
    mul_nonneg (WilsonKineticResponse.pairJetMajorant_nonneg j p y z k) (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))))

lemma pairEnergy_hessian_local_sum (n j : ℕ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (B A : Tangent n) (hB : ∀ i,‖B i‖≤1) :
    |iteratedFDeriv ℝ 2 (pairEnergy n j V T) B ![A,A]|≤9*pairSquareForm n j T 2 A := by
  rw [iteratedFDeriv_pairEnergy]
  simp only [_root_.sum_apply]
  calc
    _ ≤ ∑ p∈T,∑ y : Site 4 (doubleIndex n),∑ z : Site 4 (doubleIndex n),
      |iteratedFDeriv ℝ 2 (fun X : Tangent n => WilsonKineticResponse.pairTerm j p y z (rootedChart n V X)) B ![A,A]| :=
      (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun p _ =>
        (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun y _ => abs_sum_le_sum_abs _ _))))
    _ ≤ ∑ p∈T,∑ y : Site 4 (doubleIndex n),∑ z : Site 4 (doubleIndex n),
      (9*WilsonKineticResponse.pairJetMajorant j p y z 2)*
        (∑ i∈pairRootSupport n p y z,‖A i‖^2) :=
      Finset.sum_le_sum (fun p _ => Finset.sum_le_sum (fun y _ =>
        Finset.sum_le_sum (fun z _ => pairTerm_hessian_local n j V B A hB p y z)))
    _ = 9*(∑ p∈T,∑ y : Site 4 (doubleIndex n),∑ z : Site 4 (doubleIndex n),
      WilsonKineticResponse.pairJetMajorant j p y z 2*(∑ i∈pairRootSupport n p y z,‖A i‖^2)) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro z _
      ring
    _ = _ := rfl

lemma pairEnergy_value_remainder_local (n j : ℕ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (b X : Tangent n)
    (hb : ∀ i,‖b i‖≤1) (hX : ∀ i,‖X i‖≤1) :
    |pairEnergy n j V T X-pairEnergy n j V T b-fderiv ℝ (pairEnergy n j V T) b (X-b)|≤
      9*pairSquareForm n j T 2 (X-b) := by
  have hseg (u : ℝ) (hu : u∈Icc (0:ℝ) 1) (i : RootIndex n) : ‖(b+u • (X-b)) i‖≤1 :=
    Mettapedia.ProbabilityTheory.LogConcave.norm_affine_segment_le (hb i) (hX i) hu
  have hh := quadratic_taylor_remainder_le (pairEnergy n j V T) b (X-b)
    (K := 9*pairSquareForm n j T 2 (X-b))
    (mul_nonneg (by norm_num) (pairSquareForm_nonneg n j T 2 (X-b)))
    (fun u hu => ((contDiff_pairEnergy n j V T).of_le (by simp : (2:ℕ∞ω)≤ω)).contDiffAt)
    (fun u hu => pairEnergy_hessian_local_sum n j V T _ (X-b) (hseg u hu))
  simpa only [add_sub_cancel] using hh

lemma pair_majorant_sum_le {n : ℕ} (j : ℕ) (p : Plaquette 4 n) (k : ℕ) :
    (∑ y : Site 4 n,∑ z : Site 4 n,WilsonKineticResponse.pairJetMajorant j p y z k)≤
      WilsonKineticResponse.pairResponseBudget k := by
  apply le_trans _ (WilsonKineticResponse.weighted_pair_majorant n j p k)
  apply Finset.sum_le_sum
  intro y _
  apply Finset.sum_le_sum
  intro z _
  exact le_mul_of_one_le_left (WilsonKineticResponse.pairJetMajorant_nonneg j p y z k)
    (Real.one_le_exp (mul_nonneg WilsonKineticResponse.responseRate_pos.le (add_nonneg dist_nonneg dist_nonneg)))

lemma pairEnergy_fderiv_bound (n j : ℕ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (B : Tangent n) (hB : ∀ i,‖B i‖≤1) :
    ‖fderiv ℝ (pairEnergy n j V T) B‖≤(3*WilsonKineticResponse.pairResponseBudget 1)*(T.card:ℝ) := by
  rw [←norm_iteratedFDeriv_one,iteratedFDeriv_pairEnergy]
  calc
    _ ≤ ∑ p∈T,∑ y : Site 4 (doubleIndex n),∑ z : Site 4 (doubleIndex n),
      ‖iteratedFDeriv ℝ 1 (fun X : Tangent n => WilsonKineticResponse.pairTerm j p y z (rootedChart n V X)) B‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum (fun p _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum (fun y _ => norm_sum_le _ _))))
    _ ≤ ∑ p∈T,∑ y : Site 4 (doubleIndex n),∑ z : Site 4 (doubleIndex n),
      3*WilsonKineticResponse.pairJetMajorant j p y z 1 := by
      apply Finset.sum_le_sum
      intro p _
      apply Finset.sum_le_sum
      intro y _
      apply Finset.sum_le_sum
      intro z _
      simpa only [pow_one] using pairTerm_response n j V B hB p y z 1
    _ = 3*(∑ p∈T,∑ y : Site 4 (doubleIndex n),∑ z : Site 4 (doubleIndex n),
      WilsonKineticResponse.pairJetMajorant j p y z 1) := by simp only [Finset.mul_sum]
    _ ≤ 3*(∑ _p∈T,WilsonKineticResponse.pairResponseBudget 1) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun p _ => pair_majorant_sum_le j p 1)) (by norm_num)
    _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul];ring



/-- The selected reference as a function of the actual root coordinates. -/
abbrev referenceEnergy (n j : ℕ) (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n))) : Tangent n→ℝ :=
  fun X => energy j T (rootedChart n V X)

def referenceFirstBudget : ℝ := 12*wilsonReserve+3*WilsonKineticResponse.pairResponseBudget 1
lemma referenceFirstBudget_pos : 0<referenceFirstBudget := by
  have hD : 0≤WilsonKineticResponse.pairResponseBudget 1 := by
    unfold WilsonKineticResponse.pairResponseBudget
    positivity [WilsonKineticResponse.responseOrder_pos 1]
  unfold referenceFirstBudget
  positivity [wilsonReserve_pos]

lemma referenceEnergy_fderiv_bound (n j : ℕ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (B : Tangent n)
    (hB : ∀ i,‖B i‖≤(1/66:ℝ)) :
    ‖fderiv ℝ (referenceEnergy n j V T) B‖≤referenceFirstBudget*(T.card:ℝ) := by
  change ‖fderiv ℝ (fun X : Tangent n => energy j T (rootedChart n V X)) B‖≤_
  rw [energy_eq_wilson_add_pairs]
  have hw := (WilsonConditionalSources.contDiff_selectedEnergy n V T).differentiable (by simp)
  have hp := (contDiff_pairEnergy n j V T).differentiable (by simp)
  rw [fderiv_add ((hw.const_mul wilsonReserve).differentiableAt) hp.differentiableAt,
    fderiv_const_mul hw.differentiableAt]
  calc
    _ ≤ wilsonReserve*‖fderiv ℝ (WilsonConditionalSources.selectedEnergy n V T) B‖+
        ‖fderiv ℝ (pairEnergy n j V T) B‖ := by
      simpa only [norm_smul,Real.norm_of_nonneg wilsonReserve_pos.le] using norm_add_le
        (wilsonReserve • fderiv ℝ (WilsonConditionalSources.selectedEnergy n V T) B)
        (fderiv ℝ (pairEnergy n j V T) B)
    _ ≤ wilsonReserve*(12*(T.card:ℝ))+(3*WilsonKineticResponse.pairResponseBudget 1)*(T.card:ℝ) :=
      add_le_add (mul_le_mul_of_nonneg_left
        (WilsonConditionalSources.selectedEnergy_fderiv_bound n V T B hB) wilsonReserve_pos.le)
        (pairEnergy_fderiv_bound n j V T B (fun i => (hB i).trans (by norm_num)))
    _ = _ := by unfold referenceFirstBudget;ring


/-! ## Actual nonlinear inserted sources and their affine rows

There are three quaternion-valued rows per selected plaquette, hence twelve
real components at a general retained background. At an identity tangent
the scalar components vanish; no such reduction is made here. The error
constant is fixed before all volume, reference-index and background data.
This is a regular-chart pointwise comparison, not a sourced Haar partition
comparison or preservation theorem for a current generated interaction.
-/

theorem contDiff_row_rooted (n j : ℕ) (V : Field n)
    (p : Plaquette 4 (doubleIndex n)) (b : Bool) :
    ContDiff ℝ ω (fun A : Tangent n => row j (rootedChart n V A) p b) := by
  unfold row
  apply ContDiff.sum
  intro y _
  exact ContDiff.const_smul _ (contDiff_basedChord n V p.1 (y,p.2))

theorem row_response_rooted (n j : ℕ) (V : Field n) (B : Tangent n)
    (hB : ∀ i, ‖B i‖ ≤ 1) (p : Plaquette 4 (doubleIndex n)) (b : Bool) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun A : Tangent n => row j (rootedChart n V A) p b) B‖ ≤
      3^k*WilsonKineticResponse.responseBudget k := by
  unfold row
  have hs (y : Site 4 (doubleIndex n)) : ContDiff ℝ ω (fun A : Tangent n =>
      (if b then (factorKernel (doubleIndex n) j p.2.1.1 p.2.1.2 p.1 y).im
        else (factorKernel (doubleIndex n) j p.2.1.1 p.2.1.2 p.1 y).re) •
          WilsonKineticCompletion.chord (basedPlaquette (rootedChart n V A) p.1 (y,p.2))) :=
    ContDiff.const_smul _ (contDiff_basedChord n V p.1 (y,p.2))
  rw [iteratedFDeriv_fun_sum_apply (fun y _ => ((hs y).of_le (by simp)).contDiffAt)]
  calc
    _ ≤ ∑ y : Site 4 (doubleIndex n), ‖iteratedFDeriv ℝ k (fun A : Tangent n =>
        (if b then (factorKernel (doubleIndex n) j p.2.1.1 p.2.1.2 p.1 y).im
          else (factorKernel (doubleIndex n) j p.2.1.1 p.2.1.2 p.1 y).re) •
            WilsonKineticCompletion.chord (basedPlaquette (rootedChart n V A) p.1 (y,p.2))) B‖ :=
      norm_sum_le _ _
    _ ≤ ∑ y : Site 4 (doubleIndex n),
        Real.exp (WilsonKineticResponse.responseRate*dist (p.1,(0:Fin 4)) (y,(0:Fin 4)))*
        ‖factorKernel (doubleIndex n) j p.2.1.1 p.2.1.2 p.1 y‖*
        ‖iteratedFDeriv ℝ k (fun A : Tangent n => WilsonKineticCompletion.chord
          (basedPlaquette (rootedChart n V A) p.1 (y,p.2))) B‖ := by
      apply Finset.sum_le_sum
      intro y _
      rw [iteratedFDeriv_const_smul_apply'
        ((contDiff_basedChord n V p.1 (y,p.2)).of_le (by simp)).contDiffAt,
        norm_smul,Real.norm_eq_abs]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have hc : |if b then (factorKernel (doubleIndex n) j p.2.1.1 p.2.1.2 p.1 y).im
          else (factorKernel (doubleIndex n) j p.2.1.1 p.2.1.2 p.1 y).re| ≤
          ‖factorKernel (doubleIndex n) j p.2.1.1 p.2.1.2 p.1 y‖ := by
        cases b
        · exact Complex.abs_re_le_norm _
        · exact Complex.abs_im_le_norm _
      have he : 1 ≤ Real.exp (WilsonKineticResponse.responseRate*
          dist (p.1,(0:Fin 4)) (y,(0:Fin 4))) :=
        Real.one_le_exp (mul_nonneg WilsonKineticResponse.responseRate_pos.le dist_nonneg)
      exact hc.trans (le_mul_of_one_le_left (norm_nonneg _) he)
    _ ≤ _ := weighted_basedChord_response n j V B hB p k

theorem row_reference_bound (n j : ℕ) (V : Field n) {θ : ℝ} (hθ : 0 ≤ θ)
    (hV : ∀ p : Plaquette 4 n, ‖quaternion (holonomy (fun i => V (linkAt p i)))-1‖ ≤ θ)
    (p : Plaquette 4 (doubleIndex n)) (b : Bool) :
    ‖row j (rootedChart n V 0) p b‖ ≤ WilsonKineticResponse.responseBudget 0/2*θ := by
  have hc (y : Site 4 (doubleIndex n)) :
      |if b then (factorKernel (doubleIndex n) j p.2.1.1 p.2.1.2 p.1 y).im
        else (factorKernel (doubleIndex n) j p.2.1.1 p.2.1.2 p.1 y).re| ≤
        ‖factorKernel (doubleIndex n) j p.2.1.1 p.2.1.2 p.1 y‖ := by
    cases b
    · exact Complex.abs_re_le_norm _
    · exact Complex.abs_im_le_norm _
  have hsum : (∑ y : Site 4 (doubleIndex n),
      ‖factorKernel (doubleIndex n) j p.2.1.1 p.2.1.2 p.1 y‖) ≤
      WilsonKineticResponse.responseBudget 0/2 := by
    apply le_trans _ (WilsonKineticResponse.factorKernel_connector_budget
      (doubleIndex n) j p.2.1.1 p.2.1.2 p.1 0)
    apply Finset.sum_le_sum
    intro y _
    simp only [pow_zero,mul_one]
    exact le_mul_of_one_le_left (norm_nonneg _)
      (Real.one_le_exp (mul_nonneg WilsonKineticResponse.responseRate_pos.le dist_nonneg))
  calc
    _ ≤ ∑ y : Site 4 (doubleIndex n),
      ‖(if b then (factorKernel (doubleIndex n) j p.2.1.1 p.2.1.2 p.1 y).im
        else (factorKernel (doubleIndex n) j p.2.1.1 p.2.1.2 p.1 y).re) •
        WilsonKineticCompletion.chord (basedPlaquette (rootedChart n V 0) p.1 (y,p.2))‖ := norm_sum_le _ _
    _ ≤ ∑ y : Site 4 (doubleIndex n),
      ‖factorKernel (doubleIndex n) j p.2.1.1 p.2.1.2 p.1 y‖*θ := by
      apply Finset.sum_le_sum
      intro y _
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul (hc y) (basedChord_reference_bound n V hθ hV _ _)
        (norm_nonneg _) (norm_nonneg _)
    _ ≤ _ := by rw [←Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hsum hθ

/-- Three actual quaternion rows per plaquette: the square-root-weighted
Wilson chord and the real and imaginary factor rows. Scalar components
are not discarded at nonflat backgrounds. -/
def sourceRow (n j : ℕ) (V : Field n) (p : Plaquette 4 (doubleIndex n))
    (c : Option Bool) (A : Tangent n) : ℍ :=
  match c with
  | none => Real.sqrt wilsonReserve • WilsonKineticCompletion.chord
      (basedPlaquette (rootedChart n V A) p.1 p)
  | some b => row j (rootedChart n V A) p b

/-- The genuine value and differential of the nonlinear source row at the
retained rooted reference. The background offset remains explicit. -/
def affineSourceRow (n j : ℕ) (V : Field n) (p : Plaquette 4 (doubleIndex n))
    (c : Option Bool) (A : Tangent n) : ℍ :=
  sourceRow n j V p c 0 + fderiv ℝ (sourceRow n j V p c) 0 A

/-- The quadratic affine-row model for a selected positive-reference source.
Its rows and linearization depend on the actual retained background. -/
def affineSourceEnergy (n j : ℕ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (A : Tangent n) : ℝ :=
  (1/2:ℝ)*∑ p∈T, ∑ c : Option Bool, ‖affineSourceRow n j V p c A‖^2

/-- A fixed bound before volume, reference index, retained background and
row. The rooted chart contributes at most three per ordered derivative. -/
def sourceRowJetBudget : ℝ := 288+|WilsonKineticResponse.responseBudget 0|+
  3*|WilsonKineticResponse.responseBudget 1|+9*|WilsonKineticResponse.responseBudget 2|

lemma sourceRowJetBudget_pos : 0 < sourceRowJetBudget := by unfold sourceRowJetBudget; positivity

lemma sqrt_wilsonReserve_le_one : Real.sqrt wilsonReserve ≤ 1 := by
  apply Real.sqrt_le_one.mpr
  norm_num [wilsonReserve]

theorem contDiff_sourceRow (n j : ℕ) (V : Field n)
    (p : Plaquette 4 (doubleIndex n)) (c : Option Bool) :
    ContDiff ℝ ω (sourceRow n j V p c) := by
  cases c with
  | none => exact (contDiff_basedChord n V p.1 p).const_smul _
  | some b => exact contDiff_row_rooted n j V p b

/-- Exact nonlinear source decomposition, with the Wilson normalization
one half times the squared quaternion chord. -/
theorem referenceEnergy_eq_sourceRows (n j : ℕ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (A : Tangent n) :
    referenceEnergy n j V T A = (1/2:ℝ)*∑ p∈T, ∑ c : Option Bool, ‖sourceRow n j V p c A‖^2 := by
  unfold referenceEnergy energy
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  have hc : ‖WilsonKineticCompletion.chord (basedPlaquette (rootedChart n V A) p.1 p)‖^2 =
      2*potential (holonomy (fun i => rootedChart n V A (linkAt p i))) := by
    rw [basedPlaquette,WilsonKineticCompletion.conjugate_chord,(frame _ _).norm_map]
    exact norm_quaternion_sub_one_sq _
  rw [Fintype.sum_option,Fintype.sum_bool]
  simp only [sourceRow,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,
    Real.sq_sqrt wilsonReserve_pos.le,hc,energyTerm]
  ring

theorem sourceRow_reference_bound (n j : ℕ) (V : Field n) {θ : ℝ} (hθ : 0 ≤ θ)
    (hV : ∀ p : Plaquette 4 n, ‖quaternion (holonomy (fun i => V (linkAt p i)))-1‖ ≤ θ)
    (p : Plaquette 4 (doubleIndex n)) (c : Option Bool) :
    ‖sourceRow n j V p c 0‖ ≤ sourceRowJetBudget*θ := by
  cases c with
  | none =>
    change ‖Real.sqrt wilsonReserve • _‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    have hb : (1:ℝ) ≤ sourceRowJetBudget := by
      have h0 := abs_nonneg (WilsonKineticResponse.responseBudget 0)
      have h1 := abs_nonneg (WilsonKineticResponse.responseBudget 1)
      have h2 := abs_nonneg (WilsonKineticResponse.responseBudget 2)
      unfold sourceRowJetBudget; linarith
    exact (mul_le_mul sqrt_wilsonReserve_le_one (basedChord_reference_bound n V hθ hV _ _)
      (norm_nonneg _) zero_le_one).trans (by nlinarith only [hb,hθ])
  | some b =>
    have hb : WilsonKineticResponse.responseBudget 0/2 ≤ sourceRowJetBudget := by
      have hh := le_abs_self (WilsonKineticResponse.responseBudget 0)
      have h0 := abs_nonneg (WilsonKineticResponse.responseBudget 0)
      have h1 := abs_nonneg (WilsonKineticResponse.responseBudget 1)
      have h2 := abs_nonneg (WilsonKineticResponse.responseBudget 2)
      unfold sourceRowJetBudget
      linarith
    exact (row_reference_bound n j V hθ hV p b).trans (mul_le_mul_of_nonneg_right hb hθ)

theorem sourceRow_response (n j : ℕ) (V : Field n) (B : Tangent n)
    (hB : ∀ i, ‖B i‖ ≤ 1) (p : Plaquette 4 (doubleIndex n)) (c : Option Bool)
    (k : ℕ) (hk : k ≤ 2) :
    ‖iteratedFDeriv ℝ k (sourceRow n j V p c) B‖ ≤ sourceRowJetBudget := by
  cases c with
  | none =>
    unfold sourceRow
    rw [iteratedFDeriv_const_smul_apply'
      ((contDiff_basedChord n V p.1 p).of_le (by simp)).contDiffAt,
      norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    have hh := basedChord_response n V B hB p.1 p k
    have hconn : connectorLength p.1 p.1=0 := by simp [connectorLength]
    rw [hconn,Nat.cast_zero,mul_zero,zero_add] at hh
    have hb : 3^k*(2*(4:ℝ)^k) ≤ (288:ℝ) := by interval_cases k <;> norm_num
    have hconst : (288:ℝ) ≤ sourceRowJetBudget := by
      have h0 := abs_nonneg (WilsonKineticResponse.responseBudget 0)
      have h1 := abs_nonneg (WilsonKineticResponse.responseBudget 1)
      have h2 := abs_nonneg (WilsonKineticResponse.responseBudget 2)
      unfold sourceRowJetBudget; linarith
    exact (mul_le_mul sqrt_wilsonReserve_le_one hh (norm_nonneg _) zero_le_one).trans
      (by simpa only [one_mul] using hb.trans hconst)
  | some b =>
    have hh := row_response_rooted n j V B hB p b k
    have hconst : 3^k*WilsonKineticResponse.responseBudget k ≤ sourceRowJetBudget := by
      have h0 := le_abs_self (WilsonKineticResponse.responseBudget 0)
      have h1 := le_abs_self (WilsonKineticResponse.responseBudget 1)
      have h2 := le_abs_self (WilsonKineticResponse.responseBudget 2)
      have ha0 := abs_nonneg (WilsonKineticResponse.responseBudget 0)
      have ha1 := abs_nonneg (WilsonKineticResponse.responseBudget 1)
      have ha2 := abs_nonneg (WilsonKineticResponse.responseBudget 2)
      unfold sourceRowJetBudget
      interval_cases k <;> norm_num only [pow_zero,pow_one,one_mul,pow_succ] <;> linarith
    exact hh.trans hconst

/-- Every actual source row has a cubic norm-square error, including its
nonzero background value and all second-derivative contacts. -/
theorem sourceRow_affine_error_le (n j : ℕ) (V : Field n) {θ r : ℝ}
    (hθ : 0 ≤ θ) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hV : ∀ p : Plaquette 4 n, ‖quaternion (holonomy (fun i => V (linkAt p i)))-1‖ ≤ θ)
    (p : Plaquette 4 (doubleIndex n)) (c : Option Bool) (A : Tangent n) (hA : ‖A‖ ≤ r) :
    |‖sourceRow n j V p c A‖^2-‖affineSourceRow n j V p c A‖^2| ≤
      3*sourceRowJetBudget^2*(θ*r^2+r^3) := by
  apply square_affine_taylor_remainder_le (sourceRow n j V p c) A
    sourceRowJetBudget_pos.le hθ hr hr1 hA
    (fun _ _ => ((contDiff_sourceRow n j V p c).of_le (by simp)).contDiffAt)
    (sourceRow_reference_bound n j V hθ hV p c)
  · have hh := sourceRow_response n j V 0 (by simp) p c 1 (by norm_num)
    simpa only [norm_iteratedFDeriv_one] using hh
  · intro t ht
    apply sourceRow_response n j V (t • A) _ p c 2 le_rfl
    intro i
    rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    have hi : ‖A i‖ ≤ r := (norm_le_pi_norm A i).trans hA
    exact (mul_le_mul ht.2 hi (norm_nonneg _) zero_le_one).trans (by simpa only [one_mul] using hr1)

def sourceTaylorBudget : ℝ := 9*sourceRowJetBudget^2

lemma sourceTaylorBudget_pos : 0 < sourceTaylorBudget := by
  unfold sourceTaylorBudget
  positivity [sourceRowJetBudget_pos]

/-- A selected-set error with no ambient-volume factor. This compares the
actual nonlinear inserted source with its own affine rows; it does not
identify their matrix with an identity-background Gaussian precision. -/
theorem referenceEnergy_affine_error_le (n j : ℕ) (V : Field n) {θ r : ℝ}
    (hθ : 0 ≤ θ) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hV : ∀ p : Plaquette 4 n, ‖quaternion (holonomy (fun i => V (linkAt p i)))-1‖ ≤ θ)
    (T : Finset (Plaquette 4 (doubleIndex n))) (A : Tangent n) (hA : ‖A‖ ≤ r) :
    |referenceEnergy n j V T A-affineSourceEnergy n j V T A| ≤
      (sourceTaylorBudget/2)*(θ*r^2+r^3)*(T.card:ℝ) := by
  rw [referenceEnergy_eq_sourceRows,affineSourceEnergy,←mul_sub,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<1/2),←Finset.sum_sub_distrib]
  have hh : |∑ p∈T, ∑ c : Option Bool,
      (‖sourceRow n j V p c A‖^2-‖affineSourceRow n j V p c A‖^2)| ≤
      (T.card:ℝ)*3*(3*sourceRowJetBudget^2*(θ*r^2+r^3)) := by
    calc
      _ ≤ ∑ p∈T, ∑ c : Option Bool,
          |‖sourceRow n j V p c A‖^2-‖affineSourceRow n j V p c A‖^2| := by
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun p _ => Finset.abs_sum_le_sum_abs _ _))
      _ ≤ ∑ _p∈T, ∑ _c : Option Bool, 3*sourceRowJetBudget^2*(θ*r^2+r^3) :=
        Finset.sum_le_sum (fun p _ => Finset.sum_le_sum
          (fun c _ => sourceRow_affine_error_le n j V hθ hr hr1 hV p c A hA))
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_option,
        Fintype.card_bool,Nat.reduceAdd,nsmul_eq_mul]; ring
  have he : (∑ p∈T, ((∑ c : Option Bool, ‖sourceRow n j V p c A‖^2)-
      ∑ c : Option Bool, ‖affineSourceRow n j V p c A‖^2)) =
      ∑ p∈T, ∑ c : Option Bool,
        (‖sourceRow n j V p c A‖^2-‖affineSourceRow n j V p c A‖^2) := by
    apply Finset.sum_congr rfl
    intro p _
    exact (Finset.sum_sub_distrib _ _).symm
  rw [he]
  exact (mul_le_mul_of_nonneg_left hh (by norm_num)).trans_eq (by unfold sourceTaylorBudget; ring)

theorem affineSourceEnergy_nonneg (n j : ℕ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (A : Tangent n) :
    0 ≤ affineSourceEnergy n j V T A := by
  unfold affineSourceEnergy
  positivity

theorem affineSourceEnergy_zero (n j : ℕ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) :
    affineSourceEnergy n j V T 0 = referenceEnergy n j V T 0 := by
  rw [referenceEnergy_eq_sourceRows]
  simp only [affineSourceEnergy,affineSourceRow,map_zero,add_zero]

/-- On the thermal regular chart, the exponent error is at most a fixed
constant times `p^3 / sqrt beta` per selected plaquette. Both the retained
plaquettes and fluctuation coordinates obey the displayed chart bounds. -/
theorem referenceEnergy_affine_error_thermal (n j : ℕ) (V : Field n)
    {β p : ℝ} (hβ : 0 < β) (hp : 0 ≤ p) (hpβ : p^2 ≤ β)
    (hV : ∀ q : Plaquette 4 n,
      ‖quaternion (holonomy (fun i => V (linkAt q i)))-1‖ ≤ p/Real.sqrt β)
    (T : Finset (Plaquette 4 (doubleIndex n))) (A : Tangent n)
    (hA : ‖A‖ ≤ p/Real.sqrt β) :
    β*|referenceEnergy n j V T A-affineSourceEnergy n j V T A| ≤
      sourceTaylorBudget*p^3/Real.sqrt β*(T.card:ℝ) := by
  have hs : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  have hθ : 0 ≤ p/Real.sqrt β := div_nonneg hp hs.le
  have hθ1 : p/Real.sqrt β ≤ 1 := by
    apply (div_le_iff₀ hs).mpr
    have hh := Real.sq_sqrt hβ.le
    have hn := Real.sqrt_nonneg β
    nlinarith only [hh,hn,hp,hpβ]
  have hh := mul_le_mul_of_nonneg_left
    (referenceEnergy_affine_error_le n j V hθ hθ hθ1 hV T A hA) hβ.le
  have he : β*((sourceTaylorBudget/2)*
      ((p/Real.sqrt β)*(p/Real.sqrt β)^2+(p/Real.sqrt β)^3)*(T.card:ℝ)) =
      sourceTaylorBudget*p^3/Real.sqrt β*(T.card:ℝ) := by
    have hb : β*(p/Real.sqrt β)^3 = p^3/Real.sqrt β := by
      calc
        _ = (Real.sqrt β)^2*(p/Real.sqrt β)^3 := by rw [Real.sq_sqrt hβ.le]
        _ = _ := by field_simp
    calc
      _ = sourceTaylorBudget*(β*(p/Real.sqrt β)^3)*(T.card:ℝ) := by ring
      _ = _ := by rw [hb]; ring
  exact hh.trans_eq he

/-- Norm-one linear changes of fluctuation frame preserve the same source
error constant. The background-dependent affine rows are changed together. -/
theorem referenceEnergy_affine_error_rotated (n j : ℕ) (V : Field n) {θ r : ℝ}
    (hθ : 0 ≤ θ) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hV : ∀ p : Plaquette 4 n, ‖quaternion (holonomy (fun i => V (linkAt p i)))-1‖ ≤ θ)
    (T : Finset (Plaquette 4 (doubleIndex n)))
    (L : Tangent n →L[ℝ] Tangent n) (hL : ‖L‖ ≤ 1)
    (A : Tangent n) (hA : ‖A‖ ≤ r) :
    |referenceEnergy n j V T (L A)-affineSourceEnergy n j V T (L A)| ≤
      (sourceTaylorBudget/2)*(θ*r^2+r^3)*(T.card:ℝ) :=
  referenceEnergy_affine_error_le n j V hθ hr hr1 hV T (L A)
    (((L.le_opNorm A).trans (mul_le_mul hL hA (norm_nonneg A) zero_le_one)).trans_eq (one_mul r))


open MeasureTheory

/-- The actual nonlinear source insertion has its thermal error at every
nonnegative source strength. -/
theorem referenceSource_affine_pointwise_error (n j : ℕ) (V : Field n)
    {β p t : ℝ} (hβ : 0 < β) (hp : 0 ≤ p) (hpβ : p^2 ≤ β) (ht : 0 ≤ t)
    (hV : ∀ q : Plaquette 4 n,
      ‖quaternion (holonomy (fun i => V (linkAt q i)))-1‖ ≤ p/Real.sqrt β)
    (T : Finset (Plaquette 4 (doubleIndex n))) (A : Tangent n)
    (hA : ‖A‖ ≤ p/Real.sqrt β) :
    |t*β*referenceEnergy n j V T A-t*β*affineSourceEnergy n j V T A| ≤
      t*(sourceTaylorBudget*p^3/Real.sqrt β*(T.card:ℝ)) := by
  rw [←mul_sub,abs_mul,abs_of_nonneg (mul_nonneg ht hβ.le)]
  have hh := mul_le_mul_of_nonneg_left
    (referenceEnergy_affine_error_thermal n j V hβ hp hpβ hV T A hA) ht
  simpa only [mul_assoc] using hh

/-- The two sourced minima on the same regular chart differ by the source
replacement error, for any specified base Hamiltonian. Both minimizing
points and their chart membership are explicit; no global minimum outside
this chart is compared. -/
theorem referenceSource_affine_minimum_error (n j : ℕ) (V : Field n)
    {β p t : ℝ} (hβ : 0 < β) (hp : 0 ≤ p) (hpβ : p^2 ≤ β) (ht : 0 ≤ t)
    (hV : ∀ q : Plaquette 4 n,
      ‖quaternion (holonomy (fun i => V (linkAt q i)))-1‖ ≤ p/Real.sqrt β)
    (T : Finset (Plaquette 4 (doubleIndex n))) (H : Tangent n → ℝ)
    (b c : Tangent n) (hb : ‖b‖ ≤ p/Real.sqrt β) (hc : ‖c‖ ≤ p/Real.sqrt β)
    (hminb : IsMinOn (fun A => H A-t*β*referenceEnergy n j V T A)
      (Metric.closedBall 0 (p/Real.sqrt β)) b)
    (hminc : IsMinOn (fun A => H A-t*β*affineSourceEnergy n j V T A)
      (Metric.closedBall 0 (p/Real.sqrt β)) c) :
    |(H b-t*β*referenceEnergy n j V T b)-(H c-t*β*affineSourceEnergy n j V T c)| ≤
      t*(sourceTaylorBudget*p^3/Real.sqrt β*(T.card:ℝ)) := by
  have hbmem : b ∈ Metric.closedBall 0 (p/Real.sqrt β) := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using hb
  have hcmem : c ∈ Metric.closedBall 0 (p/Real.sqrt β) := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using hc
  have h1 := hminb hcmem
  have h2 := hminc hbmem
  change H b-t*β*referenceEnergy n j V T b ≤ H c-t*β*referenceEnergy n j V T c at h1
  change H c-t*β*affineSourceEnergy n j V T c ≤ H b-t*β*affineSourceEnergy n j V T b at h2
  have h3 := abs_le.mp (referenceSource_affine_pointwise_error n j V hβ hp hpβ ht hV T b hb)
  have h4 := abs_le.mp (referenceSource_affine_pointwise_error n j V hβ hp hpβ ht hV T c hc)
  exact abs_le.mpr ⟨by linarith only [h2,h3.2],by linarith only [h1,h4.1]⟩

/-- The logarithmic source replacement error under any specified nonzero
law supported almost everywhere on the thermal chart. The two exponential
integrability hypotheses remain explicit. -/
theorem referenceSource_affine_log_moment_error (n j : ℕ) (V : Field n)
    {β p t : ℝ} (hβ : 0 < β) (hp : 0 ≤ p) (hpβ : p^2 ≤ β) (ht : 0 ≤ t)
    (hV : ∀ q : Plaquette 4 n,
      ‖quaternion (holonomy (fun i => V (linkAt q i)))-1‖ ≤ p/Real.sqrt β)
    (T : Finset (Plaquette 4 (doubleIndex n)))
    (μ : Measure (Tangent n)) [NeZero μ]
    (hμ : ∀ᵐ A ∂μ, ‖A‖ ≤ p/Real.sqrt β)
    (he : Integrable (fun A => Real.exp (t*β*referenceEnergy n j V T A)) μ)
    (ha : Integrable (fun A => Real.exp (t*β*affineSourceEnergy n j V T A)) μ) :
    |Real.log (∫ A,Real.exp (t*β*referenceEnergy n j V T A) ∂μ)-
      Real.log (∫ A,Real.exp (t*β*affineSourceEnergy n j V T A) ∂μ)| ≤
      t*(sourceTaylorBudget*p^3/Real.sqrt β*(T.card:ℝ)) := by
  apply Mettapedia.ProbabilityTheory.ExponentialTiltEntropy.abs_log_integral_exp_sub_le μ _ _ he ha
  filter_upwards [hμ] with A hA
  exact referenceSource_affine_pointwise_error n j V hβ hp hpβ ht hV T A hA

/-- Source replacement with the actual restricted minimum retained costs
twice the pointwise exponent error. The common base minimum and measure
normalization cancel. This does not replace the current law by a Gaussian
law or reconstruct the sourced complement of the chart. -/
theorem referenceSource_affine_entropy_error (n j : ℕ) (V : Field n)
    {β p t : ℝ} (hβ : 0 < β) (hp : 0 ≤ p) (hpβ : p^2 ≤ β) (ht : 0 ≤ t)
    (hV : ∀ q : Plaquette 4 n,
      ‖quaternion (holonomy (fun i => V (linkAt q i)))-1‖ ≤ p/Real.sqrt β)
    (T : Finset (Plaquette 4 (doubleIndex n)))
    (μ : Measure (Tangent n)) [NeZero μ]
    (hμ : ∀ᵐ A ∂μ, ‖A‖ ≤ p/Real.sqrt β)
    (he : Integrable (fun A => Real.exp (t*β*referenceEnergy n j V T A)) μ)
    (ha : Integrable (fun A => Real.exp (t*β*affineSourceEnergy n j V T A)) μ)
    (H : Tangent n → ℝ) (b c : Tangent n)
    (hb : ‖b‖ ≤ p/Real.sqrt β) (hc : ‖c‖ ≤ p/Real.sqrt β)
    (hminb : IsMinOn (fun A => H A-t*β*referenceEnergy n j V T A)
      (Metric.closedBall 0 (p/Real.sqrt β)) b)
    (hminc : IsMinOn (fun A => H A-t*β*affineSourceEnergy n j V T A)
      (Metric.closedBall 0 (p/Real.sqrt β)) c) :
    |(Real.log (∫ A,Real.exp (t*β*referenceEnergy n j V T A) ∂μ)+
        (H b-t*β*referenceEnergy n j V T b))-
      (Real.log (∫ A,Real.exp (t*β*affineSourceEnergy n j V T A) ∂μ)+
        (H c-t*β*affineSourceEnergy n j V T c))| ≤
      2*t*(sourceTaylorBudget*p^3/Real.sqrt β*(T.card:ℝ)) := by
  have hl := referenceSource_affine_log_moment_error n j V hβ hp hpβ ht hV T μ hμ he ha
  have hm := referenceSource_affine_minimum_error n j V hβ hp hpβ ht hV T H b c hb hc hminb hminc
  have habs := abs_add_le
    (Real.log (∫ A,Real.exp (t*β*referenceEnergy n j V T A) ∂μ)-
      Real.log (∫ A,Real.exp (t*β*affineSourceEnergy n j V T A) ∂μ))
    ((H b-t*β*referenceEnergy n j V T b)-(H c-t*β*affineSourceEnergy n j V T c))
  have heq :
      (Real.log (∫ A,Real.exp (t*β*referenceEnergy n j V T A) ∂μ)+(H b-t*β*referenceEnergy n j V T b))-
        (Real.log (∫ A,Real.exp (t*β*affineSourceEnergy n j V T A) ∂μ)+(H c-t*β*affineSourceEnergy n j V T c)) =
      (Real.log (∫ A,Real.exp (t*β*referenceEnergy n j V T A) ∂μ)-
        Real.log (∫ A,Real.exp (t*β*affineSourceEnergy n j V T A) ∂μ))+
        ((H b-t*β*referenceEnergy n j V T b)-(H c-t*β*affineSourceEnergy n j V T c)) := by ring
  rw [heq]
  exact habs.trans ((add_le_add hl hm).trans_eq (by ring))


end Mettapedia.QuantumTheory.YangMills.WilsonConditionalReference
