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
or preservation of a generated interaction.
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

/-- Selected anchors obey the same local row budget as the full reference. -/
lemma selected_pair_support_sum_le (n j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n)))
    (a : RootIndex n → ℝ) (ha : ∀ i,0 ≤ a i) :
    (∑ p∈T,∑ y : Site 4 (doubleIndex n),∑ z : Site 4 (doubleIndex n),
      WilsonKineticResponse.pairJetMajorant j p y z 2*(∑ i∈pairRootSupport n p y z,a i)) ≤
        (6*WilsonKineticResponse.pairResponseBudget 3)*(∑ i : RootIndex n,a i) := by
  let F := Plaquette 4 (doubleIndex n) × Site 4 (doubleIndex n) × Site 4 (doubleIndex n)
  let S := fun f : F => pairRootSupport n f.1 f.2.1 f.2.2
  let c := fun f : F => if f.1∈T then WilsonKineticResponse.pairJetMajorant j f.1 f.2.1 f.2.2 2 else 0
  have hrow (i : RootIndex n) :
      (∑ f : F,if i∈S f then c f else 0) ≤ 6*WilsonKineticResponse.pairResponseBudget 3 := by
    have hp (f : F) : (if i∈S f then c f else 0) ≤
        (if rootLink n i∈pairEdges f.1 f.2.1 f.2.2 then
          WilsonKineticResponse.pairJetMajorant j f.1 f.2.1 f.2.2 2 else 0) := by
      dsimp only [S,c]
      simp only [mem_pairRootSupport]
      split_ifs <;> first | exact le_rfl | exact WilsonKineticResponse.pairJetMajorant_nonneg _ _ _ _ _
    apply (Finset.sum_le_sum (fun f _ => hp f)).trans
    simpa only [F,Fintype.sum_prod_type] using pair_incidence_le (doubleIndex n) j (rootLink n i) 2
  have hh := weighted_support_sum_le S c a ha hrow
  simpa [F,Fintype.sum_prod_type,S,c,ite_mul,Finset.sum_ite_irrel] using hh

def pairEnergy (n j : ℕ) (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n)))
    (X : Tangent n) : ℝ :=
  ∑ p∈T,∑ y : Site 4 (doubleIndex n),∑ z : Site 4 (doubleIndex n),
    WilsonKineticResponse.pairTerm j p y z (rootedChart n V X)

lemma contDiff_pairEnergy (n j : ℕ) (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n))) :
    ContDiff ℝ ω (pairEnergy n j V T) :=
  ContDiff.sum (fun p _ => ContDiff.sum (fun y _ => ContDiff.sum (fun z _ => contDiff_pairTerm n j V p y z)))

/-- A mass bound for every selected nonlocal pair interaction, uniform in volume and depth. -/
theorem pairEnergy_hessian_bound (n j : ℕ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (B A : Tangent n) (hB : ∀ i,‖B i‖ ≤ 1) :
    |iteratedFDeriv ℝ 2 (pairEnergy n j V T) B ![A,A]| ≤
      (54*WilsonKineticResponse.pairResponseBudget 3)*mass A := by
  have hd : iteratedFDeriv ℝ 2 (pairEnergy n j V T) B=
      ∑ p∈T,∑ y : Site 4 (doubleIndex n),∑ z : Site 4 (doubleIndex n),
        iteratedFDeriv ℝ 2 (fun X : Tangent n =>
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
  rw [hd]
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

private lemma radius_lower {R M q l : ℝ} (hM : 0<M)
    (h0 : l ≤ R/2) (h1 : l*(8*M) ≤ q*R) :
    l ≤ HolomorphicDiskBounds.nonzeroRadius R M q :=
  le_min h0 ((le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<8) hM)).mpr h1)

private lemma decay_lower : (1:ℝ)/(10:ℝ)^38 ≤ factorDecayRate := by
  have he1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
  have he2 : Real.exp 2 ≤ 9 := by
    convert! pow_le_pow_left₀ (Real.exp_pos 1).le he1 2 using 1 <;> norm_num [←Real.exp_nat_mul]
  have he3 : Real.exp 3 ≤ 27 := by
    convert! pow_le_pow_left₀ (Real.exp_pos 1).le he1 3 using 1 <;> norm_num [←Real.exp_nat_mul]
  have heq : Real.exp (1/4:ℝ) ≤ 3 := (Real.exp_le_exp.mpr (by norm_num : (1/4:ℝ) ≤ 1)).trans he1
  have hreg : regularMajorant ≤ 4 := by
    unfold regularMajorant
    have hh := (Real.exp_le_exp.mpr (by norm_num : (5/4:ℝ) ≤ 2)).trans he2
    linarith only [hh,heq]
  have hdiag : diagonalMajorant ≤ 400 := by
    unfold diagonalMajorant
    have hh : (Real.exp (1/4:ℝ))^10 ≤ 27 := by
      rw [←Real.exp_nat_mul]
      exact (Real.exp_le_exp.mpr (by norm_num : (10:ℝ)*(1/4) ≤ 3)).trans he3
    linarith only [hh,hreg]
  have hfilter : (1:ℝ)/13107200 ≤ filterRadius := by
    unfold filterRadius
    apply radius_lower (Real.exp_pos _)
    · norm_num
    · nlinarith only [heq]
  have hdiagonal : (1:ℝ)/13107200 ≤ diagonalRadius := by
    unfold diagonalRadius
    apply radius_lower diagonalMajorant_pos
    · norm_num
    · nlinarith only [hdiag]
  have href : (1:ℝ)/13107200 ≤ referenceRadius := le_min hfilter hdiagonal
  let M : ℝ := 65536*(1+663552*4)
  have hM : gaugeMajorant ≤ M := by unfold gaugeMajorant M;nlinarith only [hreg]
  let P : ℝ := 13107200*1056*M
  have hPpos : 0<P := by norm_num [P,M]
  have hprecision : 1/P ≤ precisionRadius := by
    unfold precisionRadius
    apply radius_lower gaugeMajorant_pos
    · have hh : 1/P ≤ ((1:ℝ)/13107200)/2 := by norm_num [P,M]
      linarith only [href,hh]
    · dsimp only [P,M] at hM ⊢
      nlinarith only [href,hM]
  let F : ℝ := P*557568*8*1107296256
  have hFpos : 0<F := by norm_num [F,P,M]
  have hfactor : 1/F ≤ factorRadius := by
    unfold factorRadius PositiveFourierFactor.radius
    apply radius_lower (by norm_num : (0:ℝ)<1107296256)
    · have hh : 1/F ≤ (1/P)/2 := by norm_num [F,P,M]
      linarith only [hprecision,hh]
    · unfold wilsonReserve
      dsimp only [F,P,M] at hprecision ⊢
      nlinarith only [hprecision]
  unfold factorDecayRate
  apply (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) Real.pi_pos)).mpr
  have hh : ((1:ℝ)/(10:ℝ)^38)*8 ≤ 1/F := by norm_num [F,P,M]
  have hp := Real.pi_le_four
  nlinarith only [hfactor,hh,hp]

private lemma coercivity_upper : localHistoryCoercivity 4 ≤ (1:ℝ)/(10:ℝ)^130 := by
  have he : (8/3:ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have he140 : (8/3:ℝ)^140 ≤ Real.exp 140 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 8/3) he 140
    simpa [←Real.exp_nat_mul] using hh
  have hx : 0 < 1-Real.exp (-(1/4:ℝ)) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hi : 1 ≤ (1-Real.exp (-(1/4:ℝ)))⁻¹ := by
    rw [←one_div]
    apply (le_div_iff₀ hx).mpr
    linarith only [Real.exp_pos (-(1/4:ℝ))]
  have hv : 1 ≤ exponentialVolumeBound 4 1 := by
    unfold exponentialVolumeBound
    norm_num only [Nat.cast_ofNat,show (1:ℝ)/4=1/4 by rfl]
    have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hi 4
    nlinarith only [hp,hi]
  have hprod : (8/3:ℝ)^140 ≤ Real.exp 140*exponentialVolumeBound 4 1 :=
    he140.trans (le_mul_of_one_le_right (Real.exp_pos _).le hv)
  unfold localHistoryCoercivity localHistoryRadius localHistoryOverlap localHistorySoft localHistoryYoung
  apply le_trans (div_le_div_of_nonneg_left (by positivity)
    (by norm_num : (0:ℝ)<48*(8/3:ℝ)^140*(4+2^32+48)) ?_) ?_
  · nlinarith only [hprod]
  · norm_num

private lemma decay_le_one : factorDecayRate ≤ 1 := by
  have hfilter : filterRadius ≤ (1/8:ℝ) := by
    have hh := HolomorphicDiskBounds.nonzeroRadius_le_half (1/4:ℝ) (Real.exp (1/4:ℝ)) (1/2:ℝ)
    norm_num at hh
    exact hh
  have href : referenceRadius ≤ (1/8:ℝ) := (min_le_left _ _).trans hfilter
  have hp : precisionRadius ≤ referenceRadius/2 := min_le_left _ _
  have hf : factorRadius ≤ (1/16:ℝ) := by linarith only [factorRadius_le_precision,hp,href]
  unfold factorDecayRate
  apply (div_le_one (mul_pos (by norm_num : (0:ℝ)<2) Real.pi_pos)).mpr
  linarith only [Real.two_le_pi,hf]


private lemma rate_budget_small : sourceRate*referenceHessianBudget ≤ (1:ℝ)/1000000000 := by
  have hd := decay_lower
  have hd0 := factorDecayRate_pos
  have hσ := sourceRate_pos.le
  have hCE : kernelBudget^2 ≤ energyUpper := by
    unfold energyUpper
    linarith only [wilsonReserve_pos]
  have hCW : wilsonReserve ≤ energyUpper := le_add_of_nonneg_right (sq_nonneg _)
  have hsk := (mul_le_mul_of_nonneg_left hCE hσ).trans sourceRate_mul_upper
  have hsw := (mul_le_mul_of_nonneg_left hCW hσ).trans sourceRate_mul_upper
  have he : Real.exp (factorDecayRate/4) ≤ 3 :=
    (Real.exp_le_exp.mpr (by linarith only [decay_le_one])).trans Real.exp_one_lt_three.le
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
  have hK := mul_le_mul_of_nonneg_left coercivity_upper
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

end Mettapedia.QuantumTheory.YangMills.WilsonConditionalReference
