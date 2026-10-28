import Mettapedia.QuantumTheory.YangMills.WilsonKineticLocality
import Mettapedia.ProbabilityTheory.ConditionalMoments

/-!
# Spatial interface costs of the selected positive Wilson reference

Changing arbitrary group variables in a finite region changes a selected
reference source by an exponentially small amount when its anchors are far
away. Ordered connector supports, including their intersections with the
region, are retained. The bounds hold on the complete group field space.
They do not assert a bound for a generated interaction remainder or pay an
unsourced large-field activity.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
noncomputable section
open Finset MeasureTheory
open scoped Classical Quaternion Topology

namespace Mettapedia.QuantumTheory.YangMills.WilsonReferenceInterfaces
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonAveragedBlock
open SU2WilsonCoordinates SU2WilsonBlockPilot SU2WilsonBlockIntegration SU2WilsonAveragedPaths
open WilsonKineticReference WilsonKineticResponse WilsonKineticLocality

/-- Fixed before all tori, reference depths, sources and group fields. -/
def spatialRate : ℝ := factorDecayRate/128

lemma spatialRate_pos : 0<spatialRate := by
  unfold spatialRate
  positivity [factorDecayRate_pos]

def interfaceBudget : ℝ :=
  128*wilsonReserve*Real.exp spatialRate+
    12*Real.exp (factorDecayRate/8)*pairResponseBudget 1

lemma interfaceBudget_nonneg : 0 ≤ interfaceBudget := by
  unfold interfaceBudget pairResponseBudget
  positivity [responseOrder_pos 1,wilsonReserve_pos]

/-- An explicit logarithmic buffer pays one unit of source entropy per
changed link. Its dependence on the source strength is retained. -/
def sourceBuffer (s : ℝ) : ℝ :=
  Real.log (1+|s| *interfaceBudget)/spatialRate

lemma sourceBuffer_nonneg (s : ℝ) : 0≤sourceBuffer s := by
  unfold sourceBuffer
  apply div_nonneg _ spatialRate_pos.le
  exact Real.log_nonneg (by nlinarith [mul_nonneg (abs_nonneg s) interfaceBudget_nonneg])

lemma source_coefficient_le_one {R s : ℝ} (hR : sourceBuffer s≤R) :
    |s| *interfaceBudget*Real.exp (-spatialRate*R)≤1 := by
  have ha : 0≤|s| *interfaceBudget := mul_nonneg (abs_nonneg s) interfaceBudget_nonneg
  have hp : 0<1+|s| *interfaceBudget := by linarith
  have hh : Real.log (1+|s| *interfaceBudget)≤spatialRate*R := by
    rw [sourceBuffer,div_le_iff₀ spatialRate_pos] at hR
    linarith only [hR]
  have he : 1+|s| *interfaceBudget≤Real.exp (spatialRate*R) := by
    simpa only [Real.exp_log hp] using Real.exp_le_exp.mpr hh
  have hm:=mul_le_mul_of_nonneg_right (show |s| *interfaceBudget≤Real.exp (spatialRate*R) by linarith only [he])
    (Real.exp_pos (-spatialRate*R)).le
  have hz : Real.exp (spatialRate*R)*Real.exp (-spatialRate*R)=1 := by
    rw [←Real.exp_add]
    simp
  exact hm.trans_eq hz

private lemma supported_oscillation {ι E : Type*} [DecidableEq ι]
    (D S : Finset ι) (f : (ι → E) → ℝ) (U W : ι → E) (M : ℝ)
    (hdep : ∀A B,(∀e∈D,A e=B e)→f A=f B)
    (hbound : ∀A,|f A|≤M) (houtside : ∀e,e∉S→U e=W e) :
    |f U-f W|≤∑e∈S,if e∈D then 2*M else 0 := by
  have hM : 0≤M := (abs_nonneg (f U)).trans (hbound U)
  by_cases h : ∃e∈S,e∈D
  · obtain ⟨e,he,heD⟩:=h
    have hs : 2*M≤∑e∈S,if e∈D then 2*M else 0 := by
      simpa only [ite_eq_left heD] using
        (single_le_sum (f:=fun i=>if i∈D then 2*M else 0)
          (fun i _=>by split_ifs <;> positivity) he)
    exact ((abs_sub (f U) (f W)).trans (by linarith [hbound U,hbound W])).trans hs
  · have he : f U=f W := hdep U W (fun e he=>houtside e (fun hs=>h ⟨e,hs,he⟩))
    rw [he,sub_self,abs_zero]
    exact sum_nonneg (fun e _=>by split_ifs <;> positivity)

lemma abs_pairTerm_le {n : ℕ} (j : ℕ) (p : Plaquette 4 n) (y z : Site 4 n)
    (U : Field n) : |pairTerm j p y z U|≤pairJetMajorant j p y z 0 := by
  have h:=pairTerm_response j U p y z 0
  simpa only [norm_iteratedFDeriv_zero,rotate_zero,Real.norm_eq_abs,pairJetMajorant] using h

/-- One changed link is charged only for the ordered supports it meets. -/
def sourceLoad {n : ℕ} (j : ℕ) (T : Finset (Plaquette 4 n)) (e : Link 4 n) : ℝ :=
  2*wilsonReserve*(∑p∈T,if e∈support p then (1:ℝ) else 0)+
    2*(∑p∈T,∑y : Site 4 n,∑z : Site 4 n,
      if e∈pairEdges p y z then pairJetMajorant j p y z 0 else 0)

lemma sourceLoad_nonneg {n : ℕ} (j : ℕ) (T : Finset (Plaquette 4 n)) (e : Link 4 n) :
    0≤sourceLoad j T e := by
  unfold sourceLoad
  apply add_nonneg
  · exact mul_nonneg (by positivity [wilsonReserve_pos])
      (sum_nonneg (fun _ _=>by split_ifs <;> norm_num))
  · apply mul_nonneg (by norm_num)
    exact sum_nonneg (fun _ _=>sum_nonneg (fun _ _=>sum_nonneg
      (fun _ _=>by split_ifs <;> first | exact pairJetMajorant_nonneg _ _ _ _ _ | rfl)))

/-- Arbitrary group values, including bad fields, are covered. -/
theorem energy_update_le {n : ℕ} (j : ℕ) (T : Finset (Plaquette 4 n))
    (S : Finset (Link 4 n)) (U W : Field n) (houtside : ∀e,e∉S→U e=W e) :
    |energy j T U-energy j T W|≤∑e∈S,sourceLoad j T e := by
  have hp (p : Plaquette 4 n) :
      |potential (holonomy (fun i=>U (linkAt p i)))-
        potential (holonomy (fun i=>W (linkAt p i)))|≤
          ∑e∈S,if e∈support p then (2:ℝ) else 0 := by
    have hh (v : Field n) : |potential (holonomy (fun i=>v (linkAt p i)))-1|≤1 := by
      exact abs_le.mpr (by have hb:=potential_bounds (holonomy (fun i=>v (linkAt p i))); constructor <;> linarith)
    have h:=supported_oscillation (support p) S
      (fun v : Field n=>potential (holonomy (fun i=>v (linkAt p i)))-1) U W 1
      (by
        intro A B h
        have he : (fun i=>A (linkAt p i))=(fun i=>B (linkAt p i)) := by
          funext i
          exact h (linkAt p i) (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
        rw [he]) hh houtside
    simpa only [sub_sub_sub_cancel_right,mul_one] using h
  have hpair (p : Plaquette 4 n) (y z : Site 4 n) :
      |pairTerm j p y z U-pairTerm j p y z W|≤
        ∑e∈S,if e∈pairEdges p y z then 2*pairJetMajorant j p y z 0 else 0 :=
    supported_oscillation _ S _ U W _ (pairTerm_depends j p y z)
      (abs_pairTerm_le j p y z) houtside
  calc
    _ ≤ ∑p∈T,(wilsonReserve*|potential (holonomy (fun i=>U (linkAt p i)))-
        potential (holonomy (fun i=>W (linkAt p i)))|+
        ∑y : Site 4 n,∑z : Site 4 n,|pairTerm j p y z U-pairTerm j p y z W|) := by
      unfold energy
      rw [←sum_sub_distrib]
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro p _
      rw [energyTerm_eq_pairs,energyTerm_eq_pairs]
      have ha:=abs_add_le (wilsonReserve*(potential (holonomy (fun i=>U (linkAt p i)))-
        potential (holonomy (fun i=>W (linkAt p i)))))
        (∑y : Site 4 n,∑z : Site 4 n,(pairTerm j p y z U-pairTerm j p y z W))
      have hs : |∑y : Site 4 n,∑z : Site 4 n,(pairTerm j p y z U-pairTerm j p y z W)|≤
          ∑y : Site 4 n,∑z : Site 4 n,|pairTerm j p y z U-pairTerm j p y z W| :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun y _=>abs_sum_le_sum_abs _ _))
      simp only [abs_mul,abs_of_pos wilsonReserve_pos] at ha
      convert (ha.trans (add_le_add le_rfl hs)) using 1
      all_goals first
      | rfl
      | (simp only [sum_sub_distrib]; congr 1; ring)
    _ ≤ ∑p∈T,(wilsonReserve*(∑e∈S,if e∈support p then (2:ℝ) else 0)+
        ∑y : Site 4 n,∑z : Site 4 n,∑e∈S,
          if e∈pairEdges p y z then 2*pairJetMajorant j p y z 0 else 0) := by
      exact sum_le_sum (fun p _=>add_le_add
        (mul_le_mul_of_nonneg_left (hp p) wilsonReserve_pos.le)
        (sum_le_sum (fun y _=>sum_le_sum (fun z _=>hpair p y z))))
    _ = _ := by
      simp only [sourceLoad,sum_add_distrib,mul_sum]
      congr 1
      · rw [sum_comm]
        apply sum_congr rfl
        intro e _
        apply sum_congr rfl
        intro p _
        split_ifs <;> ring
      · simp_rw [Finset.sum_comm (s:=univ) (t:=S)]
        rw [sum_comm]
        apply sum_congr rfl
        intro e _
        apply sum_congr rfl
        intro p _
        apply sum_congr rfl
        intro y _
        apply sum_congr rfl
        intro z _
        split_ifs <;> ring

/-- A source row with the anchor-to-changed-link spatial weight. -/
def weightedSourceLoad {n : ℕ} (j : ℕ) (T : Finset (Plaquette 4 n)) (e : Link 4 n) : ℝ :=
  2*wilsonReserve*(∑p∈T,if e∈support p then
    Real.exp (spatialRate*dist e (p.1,(0:Fin 4))) else 0)+
    2*(∑p∈T,∑y : Site 4 n,∑z : Site 4 n,if e∈pairEdges p y z then
      Real.exp (spatialRate*dist e (p.1,(0:Fin 4)))*pairJetMajorant j p y z 0 else 0)

theorem weightedSourceLoad_le {n : ℕ} (j : ℕ) (T : Finset (Plaquette 4 n)) (e : Link 4 n) :
    weightedSourceLoad j T e ≤ interfaceBudget := by
  have hc : (∑p : Plaquette 4 n,if e∈support p then (1:ℝ) else 0)≤64 := by
    have h:=card_incident_le 4 n e
    rw [←sum_filter]
    simpa only [sum_const,nsmul_eq_mul,mul_one] using (show
      ((univ.filter (fun p : Plaquette 4 n=>e∈support p)).card:ℝ)≤64 by exact_mod_cast h)
  have hlocal : (∑p∈T,if e∈support p then
      Real.exp (spatialRate*dist e (p.1,(0:Fin 4))) else 0)≤64*Real.exp spatialRate := by
    calc
      _ ≤ ∑p∈T,Real.exp spatialRate*(if e∈support p then (1:ℝ) else 0) := by
        apply sum_le_sum
        intro p _
        split_ifs with h
        · simpa only [mul_one] using Real.exp_le_exp.mpr
            (mul_le_of_le_one_right spatialRate_pos.le (support_distance_le_one p e h))
        · simp
      _ = Real.exp spatialRate*(∑p∈T,if e∈support p then (1:ℝ) else 0) := (mul_sum _ _ _).symm
      _ ≤ Real.exp spatialRate*(∑p : Plaquette 4 n,if e∈support p then (1:ℝ) else 0) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        exact sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun _ _ _=>by split_ifs <;> norm_num)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hc (Real.exp_pos spatialRate).le]
  have hp (p : Plaquette 4 n) (y z : Site 4 n) :
      (if e∈pairEdges p y z then
        Real.exp (spatialRate*dist e (p.1,(0:Fin 4)))*pairJetMajorant j p y z 0 else 0)≤
      if e∈pairEdges p y z then lengthWeightedMajorant (2*spatialRate) j p y z 0 else 0 := by
    split_ifs with h
    · unfold lengthWeightedMajorant
      apply mul_le_mul_of_nonneg_right _ (pairJetMajorant_nonneg _ _ _ _ _)
      apply Real.exp_le_exp.mpr
      have hh:=mul_le_mul_of_nonneg_left (pairEdges_distance_le p y z e h) spatialRate_pos.le
      nlinarith only [hh]
    · rfl
  have hpair : (∑p∈T,∑y : Site 4 n,∑z : Site 4 n,if e∈pairEdges p y z then
      Real.exp (spatialRate*dist e (p.1,(0:Fin 4)))*pairJetMajorant j p y z 0 else 0)≤
        6*Real.exp (factorDecayRate/8)*pairResponseBudget 1 := by
    calc
      _ ≤ ∑p∈T,∑y : Site 4 n,∑z : Site 4 n,
          if e∈pairEdges p y z then lengthWeightedMajorant (2*spatialRate) j p y z 0 else 0 :=
        sum_le_sum (fun p _=>sum_le_sum (fun y _=>sum_le_sum (fun z _=>hp p y z)))
      _ ≤ ∑p : Plaquette 4 n,∑y : Site 4 n,∑z : Site 4 n,
          if e∈pairEdges p y z then lengthWeightedMajorant (2*spatialRate) j p y z 0 else 0 := by
        apply sum_le_sum_of_subset_of_nonneg (subset_univ T)
        intro p _ _
        exact sum_nonneg (fun y _=>sum_nonneg (fun z _=>by
          split_ifs <;> first | exact lengthWeightedMajorant_nonneg _ _ _ _ _ _ | rfl))
      _ ≤ _ := by
        exact lengthWeighted_incidence_le n j e 0 (by unfold spatialRate; ring_nf; rfl)
  have hh:=add_le_add (mul_le_mul_of_nonneg_left hlocal (show (0:ℝ)≤2*wilsonReserve by positivity [wilsonReserve_pos]))
    (mul_le_mul_of_nonneg_left hpair (by norm_num : (0:ℝ)≤2))
  simpa only [weightedSourceLoad,interfaceBudget] using hh.trans_eq (by ring)

/-- Remote anchors remain in the source; their regional cost decays. -/
theorem sourceLoad_le_of_separation {n : ℕ} (j : ℕ) (T : Finset (Plaquette 4 n))
    (e : Link 4 n) (R : ℝ) (hsep : ∀p∈T,R≤dist e (p.1,(0:Fin 4))) :
    sourceLoad j T e ≤ interfaceBudget*Real.exp (-spatialRate*R) := by
  have he (p : Plaquette 4 n) (hp : p∈T) :
      Real.exp (spatialRate*R)≤Real.exp (spatialRate*dist e (p.1,(0:Fin 4))) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hsep p hp) spatialRate_pos.le)
  have hl : Real.exp (spatialRate*R)*sourceLoad j T e≤weightedSourceLoad j T e := by
    unfold sourceLoad weightedSourceLoad
    have hlocal : (∑p∈T,Real.exp (spatialRate*R)*(if e∈support p then (1:ℝ) else 0))≤
        ∑p∈T,if e∈support p then Real.exp (spatialRate*dist e (p.1,(0:Fin 4))) else 0 := by
      apply sum_le_sum
      intro p hp
      split_ifs
      · simpa using he p hp
      · simp
    have hpair : (∑p∈T,∑y : Site 4 n,∑z : Site 4 n,
        Real.exp (spatialRate*R)*(if e∈pairEdges p y z then pairJetMajorant j p y z 0 else 0))≤
        ∑p∈T,∑y : Site 4 n,∑z : Site 4 n,if e∈pairEdges p y z then
          Real.exp (spatialRate*dist e (p.1,(0:Fin 4)))*pairJetMajorant j p y z 0 else 0 := by
      apply sum_le_sum
      intro p hp
      apply sum_le_sum
      intro y _
      apply sum_le_sum
      intro z _
      split_ifs
      · exact mul_le_mul_of_nonneg_right (he p hp) (pairJetMajorant_nonneg _ _ _ _ _)
      · simp
    rw [←mul_sum] at hlocal
    simp only [←mul_sum] at hpair
    convert add_le_add (mul_le_mul_of_nonneg_left hlocal (show (0:ℝ)≤2*wilsonReserve by positivity [wilsonReserve_pos]))
      (mul_le_mul_of_nonneg_left hpair (by norm_num : (0:ℝ)≤2)) using 1
    all_goals first | rfl | ring
  have hh:=mul_le_mul_of_nonneg_left (hl.trans (weightedSourceLoad_le j T e))
    (Real.exp_pos (-spatialRate*R)).le
  have hz : Real.exp (-spatialRate*R)*Real.exp (spatialRate*R)=1 := by
    rw [←Real.exp_add]
    simp
  rw [←mul_assoc,hz,one_mul] at hh
  exact hh.trans_eq (mul_comm _ _)

theorem energy_update_decay {n : ℕ} (j : ℕ) (T : Finset (Plaquette 4 n))
    (S : Finset (Link 4 n)) (U W : Field n) (R : ℝ)
    (houtside : ∀e,e∉S→U e=W e)
    (hsep : ∀e∈S,∀p∈T,R≤dist e (p.1,(0:Fin 4))) :
    |energy j T U-energy j T W| ≤ interfaceBudget*Real.exp (-spatialRate*R)*(S.card:ℝ) := by
  apply (energy_update_le j T S U W houtside).trans
  have h:=sum_le_sum (s:=S) (fun e he=>sourceLoad_le_of_separation j T e R (hsep e he))
  simpa only [sum_const,nsmul_eq_mul,mul_comm] using h

private lemma log_moment_sub_const {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Ω → ℝ) (s a C : ℝ)
    (hi : Integrable (fun x=>Real.exp (s*(F x-a))) μ)
    (hbound : ∀ᵐx ∂μ,|F x-a|≤C) :
    |Real.log (∫x,Real.exp (s*F x) ∂μ)-s*a|≤|s| *C := by
  let f : Ω → ℝ := fun x=>Real.exp (s*(F x-a))
  have hb := Mettapedia.ProbabilityTheory.ConditionalMoments.abs_log_integral_le μ hi
    (Filter.Eventually.of_forall (fun x=>Real.exp_pos (s*(F x-a))))
    (show ∀ᵐx ∂μ,|Real.log (f x)|≤|s| *C from by
      filter_upwards [hbound] with x hx
      dsimp only [f]
      rw [Real.log_exp,abs_mul]
      exact mul_le_mul_of_nonneg_left hx (abs_nonneg s))
  have he : (∫x,Real.exp (s*F x) ∂μ)=Real.exp (s*a)*(∫x,f x ∂μ) := by
    rw [←integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x=>by
      dsimp only [f]
      rw [←Real.exp_add]
      congr 1
      ring)
  have hpos : 0<∫x,f x ∂μ := by
    apply integral_pos_iff_support_of_nonneg (fun x=>(Real.exp_pos _).le) hi |>.mpr
    have heq : Function.support f=Set.univ := Set.eq_univ_of_forall (fun x=>by
      exact (Real.exp_pos (s*(F x-a))).ne')
    rw [heq]
    simp
  rw [he,Real.log_mul (Real.exp_pos _).ne' hpos.ne',Real.log_exp]
  simpa only [add_sub_cancel_left] using hb

/-- Exact regional source comparison under any actual regional law. The
constant exterior source is subtracted explicitly, not discarded. -/
theorem log_source_moment_decay {n : ℕ} (j : ℕ) (T : Finset (Plaquette 4 n))
    (S : Finset (Link 4 n)) (W : Field n) (R s : ℝ)
    (μ : Measure (Field n)) [IsProbabilityMeasure μ]
    (houtside : ∀ᵐU ∂μ,∀e,e∉S→U e=W e)
    (hsep : ∀e∈S,∀p∈T,R≤dist e (p.1,(0:Fin 4))) :
    |Real.log (∫U,Real.exp (s*energy j T U) ∂μ)-s*energy j T W|≤
      |s| *interfaceBudget*Real.exp (-spatialRate*R)*(S.card:ℝ) := by
  have hi : Integrable (fun U : Field n=>Real.exp (s*(energy j T U-energy j T W))) μ :=
    CompactTransferGap.IntegralKernel.integrable_continuous_fun μ (by fun_prop)
  have h:=log_moment_sub_const μ (energy j T) s (energy j T W)
    (interfaceBudget*Real.exp (-spatialRate*R)*(S.card:ℝ)) hi (by
      filter_upwards [houtside] with U hU
      exact energy_update_decay j T S U W R hU hsep)
  convert h using 1
  all_goals first | rfl | ring

/-- Both actual regional partition functions are kept, including every
interaction and normalizer in the positive weight. Only the reference
source crossing the interface is estimated. -/
theorem regional_log_source_decay {n : ℕ} (j : ℕ) (T : Finset (Plaquette 4 n))
    (S : Finset (Link 4 n)) (ξ : Field n) (R s : ℝ)
    (W : C(Field n,ℝ)) (hW : ∀U,0<W U)
    (hsep : ∀e∈S,∀p∈T,R≤dist e (p.1,(0:Fin 4))) :
    |Real.log (∫u : S → SU2,W (Function.updateFinset ξ S u)*
        Real.exp (s*energy j T (Function.updateFinset ξ S u)))-
      Real.log (∫u : S → SU2,W (Function.updateFinset ξ S u))-s*energy j T ξ|≤
        |s| *interfaceBudget*Real.exp (-spatialRate*R)*(S.card:ℝ) := by
  let P : C((S → SU2),Field n) := ⟨Function.updateFinset ξ S,WilsonPinnedIntegral.continuous_updateFinset ξ S⟩
  let B : C(S → SU2,ℝ) := W.comp P
  have hB : ∀u,0<B u := fun u=>hW _
  let μ := WilsonBlockElimination.normalizedLaw volume B
  have : IsProbabilityMeasure μ := WilsonBlockElimination.isProbabilityMeasure_normalizedLaw volume B hB
  let F : C(S → SU2,ℝ) := ⟨fun u=>Real.exp (s*energy j T (P u)),by fun_prop⟩
  have h:=log_moment_sub_const μ (fun u=>energy j T (P u)) s (energy j T ξ)
    (interfaceBudget*Real.exp (-spatialRate*R)*(S.card:ℝ))
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun μ (by fun_prop))
    (Filter.Eventually.of_forall (fun u=>energy_update_decay j T S (P u) ξ R
      (fun e he=>by simp [P,Function.updateFinset,he]) hsep))
  have hz:=WilsonBlockElimination.partition_pos volume B hB
  have hzF:=WilsonBlockElimination.partition_pos volume (B*F) (fun u=>mul_pos (hB u) (Real.exp_pos _))
  change 0<∫u,B u*F u at hzF
  change |Real.log (∫u,F u ∂μ)-s*energy j T ξ|≤_ at h
  rw [WilsonBlockElimination.integral_normalizedLaw volume B hB F,
    WilsonBlockElimination.expectation,Real.log_div hzF.ne' hz.ne'] at h
  convert h using 1
  all_goals first | rfl | ring

/-- The regional comparison applies to the actual iterated Wilson density
at every finite history depth, with no regularity premise on the exterior. -/
theorem generated_regional_log_source_decay {n : ℕ} (j J : ℕ)
    (T : Finset (Plaquette 4 n)) (S : Finset (Link 4 n)) (ξ : Field n) (R s β α : ℝ)
    (hsep : ∀e∈S,∀p∈T,R≤dist e (p.1,(0:Fin 4))) :
    let W := SU2WilsonAveragedChain.density n (α*β) (J+1)
      (SU2WilsonAveragedBlock.wilsonDensity (scaleIndex n J) β)
    |Real.log (∫u : S → SU2,W (Function.updateFinset ξ S u)*
        Real.exp (s*energy j T (Function.updateFinset ξ S u)))-
      Real.log (∫u : S → SU2,W (Function.updateFinset ξ S u))-s*energy j T ξ|≤
        |s| *interfaceBudget*Real.exp (-spatialRate*R)*(S.card:ℝ) := by
  exact regional_log_source_decay j T S ξ R s _
    (SU2WilsonAveragedChain.density_pos n (α*β) (J+1) _
      (SU2WilsonAveragedBlock.wilsonDensity_pos _ _)) hsep

/-- A logarithmically growing separation pays the remote source at a
fixed cost per changed link, under the same actual regional weight. -/
theorem regional_log_source_le_card {n : ℕ} (j : ℕ) (T : Finset (Plaquette 4 n))
    (S : Finset (Link 4 n)) (ξ : Field n) (R s : ℝ)
    (W : C(Field n,ℝ)) (hW : ∀U,0<W U) (hR : sourceBuffer s≤R)
    (hsep : ∀e∈S,∀p∈T,R≤dist e (p.1,(0:Fin 4))) :
    |Real.log (∫u : S → SU2,W (Function.updateFinset ξ S u)*
        Real.exp (s*energy j T (Function.updateFinset ξ S u)))-
      Real.log (∫u : S → SU2,W (Function.updateFinset ξ S u))-s*energy j T ξ|≤(S.card:ℝ) := by
  apply (regional_log_source_decay j T S ξ R s W hW hsep).trans
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (source_coefficient_le_one hR)
    (Nat.cast_nonneg S.card)

end Mettapedia.QuantumTheory.YangMills.WilsonReferenceInterfaces
