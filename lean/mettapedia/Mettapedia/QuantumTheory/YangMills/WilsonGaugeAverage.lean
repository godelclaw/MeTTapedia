import Mettapedia.QuantumTheory.YangMills.WilsonConditionalProjection
import Mettapedia.QuantumTheory.YangMills.WilsonDyadicGeometry
import Mettapedia.QuantumTheory.YangMills.WilsonLocalResponse
import Mettapedia.QuantumTheory.YangMills.CompactTransferGap
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedGauge

/-!
# Gauge averaging of supported interactions and ordered responses

Average a real local interaction over vertex gauges with product probability
Haar measure. Its support is unchanged, every averaged term is gauge
invariant, and a gauge-invariant total interaction is reconstructed exactly.
A separately retained invariant reference and vacuum contribution remain in
the same density. Haar centering is preserved.

Every nonnegative support weight has a nonincreasing interaction norm,
including the existing cardinality and spatial tree weights. A bound with a
gauge-invariant field regulator is preserved pointwise. The same constant
one works at every prescribed order of ordered left-rotation finite
differences, with conjugated frames and repeated links included. No
commutation of rotations or estimate at an unassumed order is used.

The actual averaged SU(2) chain inherits the reconstruction statement, and
physical Wilson plaquettes give invariant exponential regulators. These
results do not establish a small supported decomposition of that chain,
identify finite differences with derivatives, or supply a curvature-relative
reserve. They remove the extra norm cost of imposing termwise gauge
invariance once the required interaction bounds have been proved.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Finset MeasureTheory
open scoped Classical Topology
namespace Mettapedia.QuantumTheory.YangMills.WilsonGaugeAverage
open StrongCouplingCrossing WilsonDyadicGeometry WilsonLocalResponse
open WilsonConditionalProjection.PairedHaar
section CompactGroup
variable {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {d n : ℕ}
local notation "Fields" => (Link d n  →  E)
local notation "Gauges" => (Site d n  →  E)
variable (ν : Measure E) [IsProbabilityMeasure ν]
  [Measure.IsMulLeftInvariant ν] [Measure.IsMulRightInvariant ν]

omit [CompactSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
lemma continuous_action : Continuous (fun p : Gauges × Fields =>
    gaugeAct p.1 p.2)  :=  by
  unfold gaugeAct
  fun_prop

omit [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
lemma action_action (g h : Gauges) (U : Fields) :
    gaugeAct g (gaugeAct h U)=gaugeAct (g*h) U  :=  by
  funext l
  simp only [gaugeAct,Pi.mul_apply]
  group

def actMap (g : Gauges) : C(Fields,Fields)  :=
  ⟨gaugeAct g,continuous_action.comp (continuous_const.prodMk continuous_id)⟩

/-- Haar projection on gauge-invariant functions, applied to each interaction. -/
def average (F : C(Fields,ℝ)) : C(Fields,ℝ)  :=
  ⟨fun U=>∫g : Gauges,F (gaugeAct g U) ∂Measure.pi (fun _=>ν),
    CompactTransferGap.ProductMeasure.continuous_integral _
      (F.continuous.comp (continuous_action.comp (continuous_snd.prodMk continuous_fst)))⟩

omit [Measure.IsMulLeftInvariant ν] [Measure.IsMulRightInvariant ν] in
@[simp] lemma average_apply (F : C(Fields,ℝ)) (U : Fields) :
    average ν F U=∫g : Gauges,F (gaugeAct g U) ∂Measure.pi (fun _=>ν) := rfl

omit [Measure.IsMulLeftInvariant ν] [Measure.IsMulRightInvariant ν] in
lemma integrable_action (F : C(Fields,ℝ)) (U : Fields) :
    Integrable (fun g : Gauges=>F (gaugeAct g U)) (Measure.pi (fun _=>ν))  :=
  CompactTransferGap.IntegralKernel.integrable_continuous_fun _
    (F.continuous.comp (continuous_action.comp (continuous_id.prodMk continuous_const)))

omit [Measure.IsMulLeftInvariant ν] in
lemma average_invariant (F : C(Fields,ℝ)) (h : Gauges) (U : Fields) :
    average ν F (gaugeAct h U)=average ν F U  :=  by
  simp only [average_apply,action_action]
  exact integral_mul_right_eq_self (fun g : Gauges=>F (gaugeAct g U)) h

omit [Measure.IsMulLeftInvariant ν] [Measure.IsMulRightInvariant ν] in
lemma average_fixed (F : C(Fields,ℝ))
    (hF : ∀(g : Gauges) U,F (gaugeAct g U)=F U) : average ν F=F  :=  by
  ext U
  simp [hF]

omit [Measure.IsMulLeftInvariant ν] [Measure.IsMulRightInvariant ν] in
/-- Gauge averaging never enlarges the coordinate support. -/
lemma average_local (F : C(Fields,ℝ)) (S : Finset (Link d n)) (hF : WilsonLocalResponse.DependsOn S F) :
    WilsonLocalResponse.DependsOn S (average ν F)  :=  by
  intro U V hUV
  apply integral_congr_ae
  exact ae_of_all _ (fun g=>hF _ _ (fun l hl=>by simp [gaugeAct,hUV l hl]))

omit [Measure.IsMulLeftInvariant ν] [Measure.IsMulRightInvariant ν] in
lemma average_norm_le (F : C(Fields,ℝ)) : ‖average ν F‖ ≤ ‖F‖  :=  by
  apply (ContinuousMap.norm_le _ (norm_nonneg F)).mpr
  intro U
  have h := norm_integral_le_of_norm_le_const (μ := Measure.pi (fun _ : Site d n=>ν))
    (f := fun g=>F (gaugeAct g U)) (C := ‖F‖) (ae_of_all _ (fun g=>F.norm_coe_le_norm _))
  simpa using h

omit [Measure.IsMulLeftInvariant ν] [Measure.IsMulRightInvariant ν] in
lemma average_regulated_bound (F : C(Fields,ℝ)) (G : Fields  →  ℝ)
    (hG : ∀(g : Gauges) U,G (gaugeAct g U)=G U) {C : ℝ}
    (hF : ∀U,|F U| ≤ C*G U) (U : Fields) : |average ν F U| ≤ C*G U  :=  by
  have h := norm_integral_le_of_norm_le_const (μ := Measure.pi (fun _ : Site d n=>ν))
    (f := fun g=>F (gaugeAct g U)) (C := C*G U) (ae_of_all _ (fun g=>by simpa [hG] using hF (gaugeAct g U)))
  simpa using h

omit [Measure.IsMulLeftInvariant ν] [Measure.IsMulRightInvariant ν] in
lemma average_zero : average ν (0 : C(Fields,ℝ))=0  :=  by ext U;simp

omit [Measure.IsMulLeftInvariant ν] [Measure.IsMulRightInvariant ν] in
lemma average_sum {I : Type*} (s : Finset I) (F : I  →  C(Fields,ℝ)) :
    average ν (∑i ∈ s,F i)=∑i ∈ s,average ν (F i)  :=  by
  ext U
  simp only [average_apply,ContinuousMap.sum_apply]
  exact integral_finsetSum _ (fun i _=>integrable_action ν (F i) U)

omit [Measure.IsMulLeftInvariant ν] [Measure.IsMulRightInvariant ν] in
lemma sum_average_eq {I : Type*} [Fintype I] (F : I  →  C(Fields,ℝ))
    (hF : ∀(g : Gauges) U,(∑i,F i (gaugeAct g U))=∑i,F i U) (U : Fields) :
    (∑i,average ν (F i) U)=∑i,F i U  :=  by
  have h := congrArg (fun f : C(Fields,ℝ)=>f U) (average_sum ν univ F)
  simp only [ContinuousMap.sum_apply] at h
  rw [←h]
  simp [hF]

lemma measurePreserving_action (g : Gauges) :
    MeasurePreserving (gaugeAct g) (Measure.pi (fun _ : Link d n=>ν)) (Measure.pi (fun _ : Link d n=>ν))  :=
  measurePreserving_pi (fun _=>ν) (fun _=>ν)
    (fun _l=>(measurePreserving_mul_right ν _).comp (measurePreserving_mul_left ν _))

lemma integral_average (F : C(Fields,ℝ)) :
    (∫U,average ν F U ∂Measure.pi (fun _ : Link d n=>ν))=∫U,F U ∂Measure.pi (fun _ : Link d n=>ν)  :=  by
  have hi : Integrable (fun p : Fields × Gauges=>F (gaugeAct p.2 p.1))
      ((Measure.pi (fun _ : Link d n=>ν)).prod (Measure.pi (fun _ : Site d n=>ν)))  :=
    CompactTransferGap.IntegralKernel.integrable_continuous_fun _
      (F.continuous.comp (continuous_action.comp (continuous_snd.prodMk continuous_fst)))
  simp only [average_apply]
  rw [←integral_prod _ hi,integral_prod_symm _ hi]
  have he (g : Gauges) :
      (∫U,F (gaugeAct g U) ∂Measure.pi (fun _ : Link d n=>ν))=∫U,F U ∂Measure.pi (fun _ : Link d n=>ν)  :=  by
    have hm := measurePreserving_action ν g
    have ht := integral_map_of_stronglyMeasurable (μ := Measure.pi (fun _ : Link d n=>ν)) hm.measurable F.continuous.stronglyMeasurable
    rw [hm.map_eq] at ht
    exact ht.symm
  simp_rw [he]
  simp

omit [Measure.IsMulLeftInvariant ν] [Measure.IsMulRightInvariant ν] in
/-- Any nonnegative support budget is preserved with constant one. -/
lemma weightedInteractionNorm_average_le (w : Finset (Link d n)  →  ℝ) (hw : ∀S,0 ≤ w S)
    (Φ : Finset (Link d n)  →  C(Fields,ℝ)) :
    weightedInteractionNorm w hw (fun S=>average ν (Φ S)) ≤ weightedInteractionNorm w hw Φ  :=  by
  apply weightedInteractionNorm_le _ _ _ (by positivity)
  intro l
  apply le_trans (b := weightedInteractionRow w hw l Φ) _ (weightedInteractionRow_le _ _ _ _)
  apply sum_le_sum
  intro S _
  exact mul_le_mul_of_nonneg_left (average_norm_le ν (Φ S)) (hw S)

omit [Measure.IsMulLeftInvariant ν] [Measure.IsMulRightInvariant ν] in
lemma interactionNorm_average_le (a : ℝ) (Φ : Finset (Link d n)  →  C(Fields,ℝ)) :
    interactionNorm a (fun S=>average ν (Φ S)) ≤ interactionNorm a Φ  :=
  weightedInteractionNorm_average_le ν _ (fun _=>(Real.exp_pos _).le) Φ

omit [Measure.IsMulLeftInvariant ν] [Measure.IsMulRightInvariant ν] in
lemma spatialInteractionNorm_average_le (a η : ℝ) (Φ : Finset (Link d n)  →  C(Fields,ℝ)) :
    spatialInteractionNorm a η (fun S=>average ν (Φ S)) ≤ spatialInteractionNorm a η Φ  :=
  weightedInteractionNorm_average_le ν _ (fun _=>(Real.exp_pos _).le) Φ

omit [Measure.IsMulLeftInvariant ν] [Measure.IsMulRightInvariant ν] in
/-- Gauge completion leaves the reference, vacuum and actual reconstructed density intact. -/
lemma reconstruction_average (W R : C(Fields,ℝ)) (v : ℝ)
    (Φ : Finset (Link d n)  →  C(Fields,ℝ))
    (hW : ∀(g : Gauges) U,W (gaugeAct g U)=W U)
    (hR : ∀(g : Gauges) U,R (gaugeAct g U)=R U)
    (hrep : ∀U,W U=Real.exp (v+R U+∑S,Φ S U)) (U : Fields) :
    W U=Real.exp (v+R U+∑S,average ν (Φ S) U)  :=  by
  have ht (g : Gauges) (U : Fields) : (∑S,Φ S (gaugeAct g U))=∑S,Φ S U  :=  by
    have hh := hW g U
    rw [hrep,hrep,hR] at hh
    have hlin := Real.exp_injective hh
    linarith only [hlin]
  rw [hrep,sum_average_eq ν Φ ht]

abbrev Rotation (d n : ℕ) (E : Type*)  :=  Link d n × E

/-- A genuine left multiplication on the chosen link. -/
def rotateAt (r : Rotation d n E) (U : Fields) : Fields :=
  Function.update U r.1 (r.2*U r.1)

def rotationMap (r : Rotation d n E) : C(Fields,Fields) :=
  ⟨rotateAt r,by unfold rotateAt;fun_prop⟩

/-- Gauge transport conjugates the rotation by its source frame. -/
def frameRotation (g : Gauges) (r : Rotation d n E) : Rotation d n E :=
  (r.1,g r.1.1*r.2*(g r.1.1)⁻¹)

omit [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
lemma action_rotate (g : Gauges) (r : Rotation d n E) (U : Fields) :
    gaugeAct g (rotateAt r U)=rotateAt (frameRotation g r) (gaugeAct g U)  :=  by
  funext l
  by_cases hl : l=r.1
  · subst l
    simp only [gaugeAct,rotateAt,frameRotation,Function.update_self]
    group
  · simp [gaugeAct,rotateAt,frameRotation,Function.update_of_ne hl]

/-- Ordered differences; coincident links are retained in their given order. -/
def word (F : C(Fields,ℝ)) : List (Rotation d n E)  →  C(Fields,ℝ)
  | []=>F
  | r::rs=>(word F rs).comp (rotationMap r)-word F rs

omit [CompactSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
lemma word_covariance (F : C(Fields,ℝ)) (rs : List (Rotation d n E))
    (g : Gauges) (U : Fields) :
    word F (rs.map (frameRotation g)) (gaugeAct g U)=word (F.comp (actMap g)) rs U  :=  by
  induction rs generalizing U with
  | nil=>rfl
  | cons r rs ih=>
    change word F (rs.map (frameRotation g)) (rotateAt (frameRotation g r) (gaugeAct g U))-
      word F (rs.map (frameRotation g)) (gaugeAct g U)=_
    rw [←action_rotate,ih,ih]
    rfl

omit [CompactSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
lemma continuous_word_action (F : C(Fields,ℝ)) (rs : List (Rotation d n E)) (U : Fields) :
    Continuous (fun g : Gauges=>word (F.comp (actMap g)) rs U)  :=  by
  induction rs generalizing U with
  | nil=>exact F.continuous.comp (continuous_action.comp (continuous_id.prodMk continuous_const))
  | cons r rs ih=>exact (ih (rotateAt r U)).sub (ih U)

omit [Measure.IsMulLeftInvariant ν] [Measure.IsMulRightInvariant ν] in
/-- Exact response identity before taking an absolute value. -/
lemma word_average (F : C(Fields,ℝ)) (rs : List (Rotation d n E)) (U : Fields) :
    word (average ν F) rs U=
      ∫g : Gauges,word F (rs.map (frameRotation g)) (gaugeAct g U) ∂Measure.pi (fun _=>ν)  :=  by
  have he : word (average ν F) rs U=
      ∫g : Gauges,word (F.comp (actMap g)) rs U ∂Measure.pi (fun _=>ν)  :=  by
    induction rs generalizing U with
    | nil=>rfl
    | cons r rs ih=>
      change word (average ν F) rs (rotateAt r U)-word (average ν F) rs U=_
      rw [ih,ih,←integral_sub
        (CompactTransferGap.IntegralKernel.integrable_continuous_fun _ (continuous_word_action F rs _))
        (CompactTransferGap.IntegralKernel.integrable_continuous_fun _ (continuous_word_action F rs _))]
      rfl
  rw [he]
  exact integral_congr_ae (ae_of_all _ (fun g=>(word_covariance F rs g U).symm))

def wordBudget (δ : GroupSeminorm E) (rs : List (Rotation d n E)) : ℝ :=
  (rs.map (fun r=>δ r.2)).prod

omit [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
lemma frameRotation_budget (δ : GroupSeminorm E)
    (hδ : ∀g u : E,δ (g*u*g⁻¹)=δ u) (rs : List (Rotation d n E)) (g : Gauges) :
    wordBudget δ (rs.map (frameRotation g))=wordBudget δ rs  :=  by
  simp only [wordBudget,List.map_map,Function.comp_def,frameRotation,hδ]

omit [Measure.IsMulLeftInvariant ν] [Measure.IsMulRightInvariant ν] in
/-- Every prescribed ordered finite-difference budget is preserved with constant one.
No bound at an unassumed order is inferred. -/
theorem word_average_regulated_bound (δ : GroupSeminorm E)
    (hδ : ∀g u : E,δ (g*u*g⁻¹)=δ u) (h : ℝ) (k : ℕ)
    (G : Fields  →  ℝ) (hG : ∀(g : Gauges) U,G (gaugeAct g U)=G U)
    (F : C(Fields,ℝ)) (C : ℝ)
    (hF : ∀rs : List (Rotation d n E),rs.length=k →
      (∀r ∈ rs,δ r.2 ≤ h) → ∀U,|word F rs U| ≤ C*G U*wordBudget δ rs)
    (rs : List (Rotation d n E)) (hk : rs.length=k) (hr : ∀r ∈ rs,δ r.2 ≤ h) (U : Fields) :
    |word (average ν F) rs U| ≤ C*G U*wordBudget δ rs  :=  by
  rw [word_average]
  have hbound (g : Gauges) :
      ‖word F (rs.map (frameRotation g)) (gaugeAct g U)‖ ≤ C*G U*wordBudget δ rs  :=  by
    have ha : ∀r ∈ rs.map (frameRotation g),δ r.2 ≤ h  :=  by
      intro r hmem
      obtain ⟨r0,hr0,rfl⟩ := List.mem_map.mp hmem
      simpa only [frameRotation,hδ] using hr r0 hr0
    simpa only [Real.norm_eq_abs,hG,frameRotation_budget δ hδ] using
      hF (rs.map (frameRotation g)) (by simpa using hk) ha (gaugeAct g U)
  have hh := norm_integral_le_of_norm_le_const (μ := Measure.pi (fun _ : Site d n=>ν))
    (f := fun g=>word F (rs.map (frameRotation g)) (gaugeAct g U))
    (C := C*G U*wordBudget δ rs) (ae_of_all _ hbound)
  simpa using hh

end CompactGroup

section ActualSU2
open SU2WilsonBlockPilot

/-- A gauge-invariant regulator on the actual physical coarse plaquettes. -/
def wilsonRegulator (n : ℕ) (T : Finset (Plaquette 4 n)) (c : ℝ) :
    C(Link 4 n  →  SU2,ℝ) :=
  ⟨fun U=>Real.exp (c*∑p ∈ T,SU2WilsonAssembly.ScaleTwo.plaquetteAction p U),by fun_prop⟩

lemma wilsonRegulator_gauge (n : ℕ) (T : Finset (Plaquette 4 n)) (c : ℝ)
    (g : Site 4 n  →  SU2) (U : Link 4 n  →  SU2) :
    wilsonRegulator n T c (gaugeAct g U)=wilsonRegulator n T c U  :=  by
  simp only [wilsonRegulator,ContinuousMap.coe_mk,SU2WilsonAssembly.ScaleTwo.plaquetteAction_gauge]

/-- Any supported decomposition of the actual chain density can be completed
termwise without replacing its generated law or reference interaction. -/
theorem chain_reconstruction_average (n j : ℕ) (s : ℝ)
    (W : C(Link 4 (scaleIndex n j)  →  SU2,ℝ))
    (hW : ∀(g : Site 4 (scaleIndex n j)  →  SU2) U,W (gaugeAct g U)=W U)
    (R : C(Link 4 n  →  SU2,ℝ)) (v : ℝ)
    (Φ : Finset (Link 4 n)  →  C(Link 4 n  →  SU2,ℝ))
    (hR : ∀(g : Site 4 n  →  SU2) U,R (gaugeAct g U)=R U)
    (hrep : ∀U,SU2WilsonAveragedChain.density n s j W U=Real.exp (v+R U+∑S,Φ S U))
    (U : Link 4 n  →  SU2) :
    SU2WilsonAveragedChain.density n s j W U=
      Real.exp (v+R U+∑S,average volume (Φ S) U)  :=
  reconstruction_average volume _ R v Φ (SU2WilsonAveragedGauge.chain_density_gauge n s j W hW) hR hrep U

end ActualSU2
end Mettapedia.QuantumTheory.YangMills.WilsonGaugeAverage
