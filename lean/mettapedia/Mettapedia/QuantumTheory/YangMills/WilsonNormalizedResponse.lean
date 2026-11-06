/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.Analysis.OrderedQuotientJets
import Mettapedia.QuantumTheory.YangMills.WilsonGeneratedRegionalJets
import Mettapedia.QuantumTheory.YangMills.WilsonReferenceBoundaryLocality

/-!
# Retained-field responses of normalized Wilson conditional laws

For a compact probability space, a positive continuous incoming density `A`,
and continuous quaternion means of norm at most one, the actual conditional
law has density `A(x) K(V,x) / ∫ A K(V,·)`. Its ordered retained-field responses
through order four are bounded pointwise by `a_k [4(s+1)]^k` times that density,
where `(a_0,…,a_4) = (1,2,6,26,150)` and `s > 0`.

Every derivative of the conditional normalizer is retained. Integrating gives
an L¹ bound; a nonnegative input mark keeps its actual conditional mass. The
same estimate applies to the true derivatives of the transported mark. No
input derivatives are required, so an arbitrary positive finite generated
prefix is allowed without a depth factor.

The concrete applications cover the actual averaged chain and the complete
winding reference multiplied by the actual normalized kernel. Derivatives are
in the next retained output field. Fine exterior derivatives, field-dependent
marks or cutoffs, small bad-region mass and spatial activity summability are
separate obligations. The reference is not identified with the generated law.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace Mettapedia.QuantumTheory.YangMills.WilsonNormalizedResponse
open MeasureTheory Finset
open scoped Classical Quaternion Topology
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedKernel
open WilsonKernelOutputResponse WilsonOrderedLie WilsonGeneratedRegionalJets
open Mettapedia.Analysis.OrderedQuotientJets
variable {ι : Type} [DecidableEq ι]

/-- Genuine derivatives along every ordered word of length at most four. -/
def WordDifferentiable (F : (ι→SU2)→ℝ) : Prop :=
  ∀w : List (ι×Frame), w.length<4 → ∀r : ι×Frame, ∀V : ι→SU2,
    HasDerivAt (fun t : ℝ=>realResponse F w (rotateLink r.1 r.2 t V))
      (realResponse F (w++[r]) V) 0

def normalizedResponse (F Z : (ι→SU2)→ℝ) (w : List (ι×Frame)) (V : ι→SU2) : ℝ :=
  realResponse F w V / Z V

lemma normalizedResponse_hasDerivAt (F Z : (ι→SU2)→ℝ)
    (hF : WordDifferentiable F) (hZ : WordDifferentiable Z)
    (hZpos : ∀V,0<Z V) (w : List (ι×Frame)) (hw : w.length<4)
    (r : ι×Frame) (V : ι→SU2) :
    HasDerivAt (fun t : ℝ=>normalizedResponse F Z w (rotateLink r.1 r.2 t V))
      (normalizedResponse F Z (w++[r]) V-
        normalizedResponse F Z w V*normalizedResponse Z Z [r] V) 0 := by
  have hh:=hasDerivAt_normalized (hF w hw r V) (hZ [] (by simp) r V)
    (show Z (rotateLink r.1 r.2 0 V)≠0 by rw [rotateLink_zero];exact (hZpos V).ne')
  simpa only [normalizedResponse,rotateLink_zero,realResponse,List.nil_append] using hh

theorem quotient_response1 (F Z : (ι→SU2)→ℝ)
    (hF : WordDifferentiable F) (hZ : WordDifferentiable Z)
    (hZpos : ∀V,0<Z V) (a : ι×Frame) (V : ι→SU2) :
    realResponse (fun U=>F U/Z U) [a] V=
      jet1 (fun w=>normalizedResponse F Z w V) (fun w=>normalizedResponse Z Z w V) a := by
  have he : (fun U=>F U/Z U)=fun U=>jet0
      (fun w=>normalizedResponse F Z w U) (fun w=>normalizedResponse Z Z w U) := by
    funext U
    simp only [jet0,normalizedResponse,realResponse,one_mul]
  rw [he]
  have hh:=hasDerivAt_jet0
    (fun t w=>normalizedResponse F Z w (rotateLink a.1 a.2 t V))
    (fun t w=>normalizedResponse Z Z w (rotateLink a.1 a.2 t V)) a
    (fun w hw=>by simpa only [rotateLink_zero] using normalizedResponse_hasDerivAt F Z hF hZ hZpos w (by omega) a V)
    (fun w hw=>by simpa only [rotateLink_zero] using normalizedResponse_hasDerivAt Z Z hZ hZ hZpos w (by omega) a V)
  simpa only [realResponse,rotateLink_zero] using hh.deriv

theorem quotient_response2 (F Z : (ι→SU2)→ℝ)
    (hF : WordDifferentiable F) (hZ : WordDifferentiable Z)
    (hZpos : ∀V,0<Z V) (a b : ι×Frame) (V : ι→SU2) :
    realResponse (fun U=>F U/Z U) [a,b] V=
      jet2 (fun w=>normalizedResponse F Z w V) (fun w=>normalizedResponse Z Z w V) a b := by
  have he : realResponse (fun U=>F U/Z U) [a]=fun U=>jet1
      (fun w=>normalizedResponse F Z w U) (fun w=>normalizedResponse Z Z w U) a := by
    funext U
    exact quotient_response1 F Z hF hZ hZpos a U
  rw [show [a,b]=[a]++[b] by rfl,realResponse_append,he]
  have hh:=hasDerivAt_jet1
    (fun t w=>normalizedResponse F Z w (rotateLink b.1 b.2 t V))
    (fun t w=>normalizedResponse Z Z w (rotateLink b.1 b.2 t V)) a b
    (fun w hw=>by simpa only [rotateLink_zero] using normalizedResponse_hasDerivAt F Z hF hZ hZpos w (by omega) b V)
    (fun w hw=>by simpa only [rotateLink_zero] using normalizedResponse_hasDerivAt Z Z hZ hZ hZpos w (by omega) b V)
  simpa only [realResponse,rotateLink_zero] using hh.deriv

theorem quotient_response3 (F Z : (ι→SU2)→ℝ)
    (hF : WordDifferentiable F) (hZ : WordDifferentiable Z)
    (hZpos : ∀V,0<Z V) (a b c : ι×Frame) (V : ι→SU2) :
    realResponse (fun U=>F U/Z U) [a,b,c] V=
      jet3 (fun w=>normalizedResponse F Z w V) (fun w=>normalizedResponse Z Z w V) a b c := by
  have he : realResponse (fun U=>F U/Z U) [a,b]=fun U=>jet2
      (fun w=>normalizedResponse F Z w U) (fun w=>normalizedResponse Z Z w U) a b := by
    funext U
    exact quotient_response2 F Z hF hZ hZpos a b U
  rw [show [a,b,c]=[a,b]++[c] by rfl,realResponse_append,he]
  have hh:=hasDerivAt_jet2
    (fun t w=>normalizedResponse F Z w (rotateLink c.1 c.2 t V))
    (fun t w=>normalizedResponse Z Z w (rotateLink c.1 c.2 t V)) a b c
    (fun w hw=>by simpa only [rotateLink_zero] using normalizedResponse_hasDerivAt F Z hF hZ hZpos w (by omega) c V)
    (fun w hw=>by simpa only [rotateLink_zero] using normalizedResponse_hasDerivAt Z Z hZ hZ hZpos w (by omega) c V)
  simpa only [realResponse,rotateLink_zero] using hh.deriv

theorem quotient_response4 (F Z : (ι→SU2)→ℝ)
    (hF : WordDifferentiable F) (hZ : WordDifferentiable Z)
    (hZpos : ∀V,0<Z V) (a b c d : ι×Frame) (V : ι→SU2) :
    realResponse (fun U=>F U/Z U) [a,b,c,d] V=
      jet4 (fun w=>normalizedResponse F Z w V) (fun w=>normalizedResponse Z Z w V) a b c d := by
  have he : realResponse (fun U=>F U/Z U) [a,b,c]=fun U=>jet3
      (fun w=>normalizedResponse F Z w U) (fun w=>normalizedResponse Z Z w U) a b c := by
    funext U
    exact quotient_response3 F Z hF hZ hZpos a b c U
  rw [show [a,b,c,d]=[a,b,c]++[d] by rfl,realResponse_append,he]
  have hh:=hasDerivAt_jet3
    (fun t w=>normalizedResponse F Z w (rotateLink d.1 d.2 t V))
    (fun t w=>normalizedResponse Z Z w (rotateLink d.1 d.2 t V)) a b c d
    (fun w hw=>by simpa only [rotateLink_zero] using normalizedResponse_hasDerivAt F Z hF hZ hZpos w (by omega) d V)
    (fun w hw=>by simpa only [rotateLink_zero] using normalizedResponse_hasDerivAt Z Z hZ hZ hZpos w (by omega) d V)
  simpa only [realResponse,rotateLink_zero] using hh.deriv

/-- Absolute coefficient budget through order four. Only lengths at most four
are used in the response estimates below. -/
def quotientCoefficient : ℕ→ℝ
  | 0=>1
  | 1=>2
  | 2=>6
  | 3=>26
  | _=>150

lemma quotientCoefficient_pos (k : ℕ) : 0<quotientCoefficient k := by
  rcases k with _|_|_|_|k
  · norm_num [quotientCoefficient]
  · norm_num [quotientCoefficient]
  · norm_num [quotientCoefficient]
  · norm_num [quotientCoefficient]
  · change (0:ℝ)<150
    norm_num

theorem quotient_response_bound (F Z : (ι→SU2)→ℝ)
    (hF : WordDifferentiable F) (hZ : WordDifferentiable Z)
    (hZpos : ∀V,0<Z V) {C A : ℝ} (hC : 0≤C) (hA : 0≤A) (V : ι→SU2)
    (hFn : ∀w : List (ι×Frame),w.length≤4 → |realResponse F w V|≤C^w.length*A)
    (hZn : ∀w : List (ι×Frame),w.length≤4 → |realResponse Z w V|≤C^w.length*Z V)
    (w : List (ι×Frame)) (hw : w.length≤4) :
    |realResponse (fun U=>F U/Z U) w V|≤quotientCoefficient w.length*C^w.length*(A/Z V) := by
  have hn (v : List (ι×Frame)) (hv : v.length≤4) :
      |normalizedResponse F Z v V|≤C^v.length*(A/Z V) := by
    unfold normalizedResponse
    rw [abs_div,abs_of_pos (hZpos V)]
    exact (div_le_div_of_nonneg_right (hFn v hv) (hZpos V).le).trans_eq (by ring)
  have hz (v : List (ι×Frame)) (hv : v.length≤4) :
      |normalizedResponse Z Z v V|≤C^v.length := by
    unfold normalizedResponse
    rw [abs_div,abs_of_pos (hZpos V)]
    exact (div_le_div_of_nonneg_right (hZn v hv) (hZpos V).le).trans_eq
      (mul_div_cancel_right₀ _ (hZpos V).ne')
  rcases w with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,w⟩⟩⟩⟩⟩
  · have hh:=hFn [] (by simp)
    simpa only [realResponse,List.length_nil,quotientCoefficient,pow_zero,one_mul,
      abs_div,abs_of_pos (hZpos V)] using div_le_div_of_nonneg_right hh (hZpos V).le
  · rw [quotient_response1 F Z hF hZ hZpos a V]
    exact jet1_bound _ _ hC (div_nonneg hA (hZpos V).le)
      (fun v hv=>hn v (by omega)) (fun v hv=>hz v (by omega)) a
  · rw [quotient_response2 F Z hF hZ hZpos a b V]
    exact jet2_bound _ _ hC (div_nonneg hA (hZpos V).le)
      (fun v hv=>hn v (by omega)) (fun v hv=>hz v (by omega)) a b
  · rw [quotient_response3 F Z hF hZ hZpos a b c V]
    exact jet3_bound _ _ hC (div_nonneg hA (hZpos V).le)
      (fun v hv=>hn v (by omega)) (fun v hv=>hz v (by omega)) a b c
  · rw [quotient_response4 F Z hF hZ hZpos a b c d V]
    exact jet4_bound _ _ hC (div_nonneg hA (hZpos V).le)
      (fun v hv=>hn v (by omega)) (fun v hv=>hz v (by omega)) a b c d
  · simp only [List.length_cons] at hw
    omega


section Mixture
variable [Fintype ι]
open WilsonGeneratedFisher WilsonKernelPatternResponse
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
  [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ]

lemma product_wordDifferentiable {s : ℝ} (hs : 0<s) (Q : ι→ℍ) :
    WordDifferentiable (productDensity s Q) := by
  intro w hw r V
  simpa only [empty_pattern] using hasDerivAt_pattern_response hs.ne' (one_ne_zero : (1:ℝ)≠0)
    Q ∅ w hw r.1 r.2 V

omit [Fintype ι] in
lemma realResponse_const_mul (F : (ι→SU2)→ℝ) (hF : WordDifferentiable F)
    (c : ℝ) (w : List (ι×Frame)) (hw : w.length≤4) :
    realResponse (fun V=>c*F V) w=fun V=>c*realResponse F w V := by
  induction w using List.reverseRecOn with
  | nil=>rfl
  | append_singleton w r ih=>
    have hw' : w.length<4 := by simp only [List.length_append,List.length_singleton] at hw;omega
    rw [realResponse_append,ih (by omega)]
    funext V
    simpa only [realResponse] using ((hF w hw' r V).const_mul c).deriv

omit [Fintype ι] in
lemma const_mul_wordDifferentiable (F : (ι→SU2)→ℝ) (hF : WordDifferentiable F) (c : ℝ) :
    WordDifferentiable (fun V=>c*F V) := by
  intro w hw r V
  have hh:=(hF w hw r V).const_mul c
  simpa only [realResponse_const_mul F hF c w (by omega),
    realResponse_const_mul F hF c (w++[r]) (by simp only [List.length_append,List.length_singleton];omega)] using hh

lemma mixture_wordDifferentiable {s : ℝ} (hs : 0<s) (Q : ι→C(X,ℍ)) (A : C(X,ℝ)) :
    WordDifferentiable (fun V=>∫x,A x*productDensity s (fun i=>Q i x) V ∂μ) := by
  intro w hw r V
  let f (t : ℝ) (x : X):=A x*realResponse (productDensity s (fun i=>Q i x)) w (rotateLink r.1 r.2 t V)
  let rate (t : ℝ) (x : X):=A x*realResponse (productDensity s (fun i=>Q i x))
    (w++[r]) (rotateLink r.1 r.2 t V)
  have hrot : Continuous (fun z : ℝ×X=>(z.2,rotateLink r.1 r.2 z.1 V)) := by
    apply continuous_snd.prodMk
    apply continuous_pi
    intro i
    by_cases hi : i=r.1
    · simp only [rotateLink,hi,ite_true];fun_prop
    · simp only [rotateLink,hi,ite_false];fun_prop
  have hA : Continuous (fun z : ℝ×X=>A z.2):=A.continuous.comp continuous_snd
  have hF := (continuous_product_response hs Q w (by omega)).comp hrot
  have hR := (continuous_product_response hs Q (w++[r]) (by simp only [List.length_append,List.length_singleton];omega)).comp hrot
  have hf : Continuous f.uncurry:=by
    simpa only [Function.comp_def,Function.uncurry_def,Pi.mul_def,f] using hA.mul hF
  have hr : Continuous rate.uncurry:=by
    simpa only [Function.comp_def,Function.uncurry_def,Pi.mul_def,rate] using hA.mul hR
  have hd (t : ℝ) (x : X) : HasDerivAt (fun z=>f z x) (rate t x) t:=
    (derivative_at_rotateLink r.1 r.2 _ _
      (fun U=>product_wordDifferentiable hs (fun i=>Q i x) w hw r U) V t).const_mul (A x)
  have hh:=Mettapedia.Analysis.CompactMeanContinuousRate.hasDerivAt_integral_of_continuous μ f rate hf hr hd 0
  simpa only [mixture_response μ hs Q A w (by omega),
    mixture_response μ hs Q A (w++[r]) (by simp only [List.length_append,List.length_singleton];omega),
    f,rate,rotateLink_zero] using hh

def mixtureDensity (s : ℝ) (Q : ι→C(X,ℍ)) (A : C(X,ℝ)) (V : ι→SU2) : ℝ :=
  ∫x,A x*productDensity s (fun i=>Q i x) V ∂μ

def conditionalDensity (s : ℝ) (Q : ι→C(X,ℍ)) (A : C(X,ℝ)) (V : ι→SU2) (x : X) : ℝ :=
  A x*productDensity s (fun i=>Q i x) V / mixtureDensity μ s Q A V

omit [DecidableEq ι] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X] in
lemma continuous_product_input (s : ℝ) (Q : ι→C(X,ℍ)) (V : ι→SU2) :
    Continuous (fun x=>productDensity s (fun i=>Q i x) V) := by
  have hc : Continuous (fun x:X=>((fun i=>Q i x),V)) := (continuous_pi (fun i=>(Q i).continuous)).prodMk continuous_const
  have hh := (continuous_productDensity s).comp hc
  exact hh

omit [DecidableEq ι] [Nonempty X] in
lemma mixtureDensity_pos (s : ℝ) (Q : ι→C(X,ℍ)) (A : C(X,ℝ)) (hA : ∀x,0<A x) (V : ι→SU2) :
    0<mixtureDensity μ s Q A V :=
  WilsonBlockElimination.partition_pos μ
    ⟨fun x=>A x*productDensity s (fun i=>Q i x) V,A.continuous.mul (continuous_product_input s Q V)⟩
    (fun x=>mul_pos (hA x) (productDensity_pos _ _ _))

omit [DecidableEq ι] [CompactSpace X] [Nonempty X] [BorelSpace X] [IsProbabilityMeasure μ] in
@[fun_prop] lemma continuous_conditionalDensity_input (s : ℝ) (Q : ι→C(X,ℍ))
    (A : C(X,ℝ)) (V : ι→SU2) : Continuous (conditionalDensity μ s Q A V) :=
  (A.continuous.mul (continuous_product_input s Q V)).div_const _

omit [DecidableEq ι] [Nonempty X] in
lemma conditionalDensity_pos (s : ℝ) (Q : ι→C(X,ℍ)) (A : C(X,ℝ)) (hA : ∀x,0<A x)
    (V : ι→SU2) (x : X) : 0<conditionalDensity μ s Q A V x :=
  div_pos (mul_pos (hA x) (productDensity_pos _ _ _)) (mixtureDensity_pos μ s Q A hA V)

omit [DecidableEq ι] [Nonempty X] in
theorem integral_conditionalDensity (s : ℝ) (Q : ι→C(X,ℍ)) (A : C(X,ℝ)) (hA : ∀x,0<A x)
    (V : ι→SU2) : (∫x,conditionalDensity μ s Q A V x ∂μ)=1 := by
  simp only [conditionalDensity,integral_div]
  exact div_self (mixtureDensity_pos μ s Q A hA V).ne'

/-- Pointwise response bound for the actual conditional density. The input
weight is arbitrary, positive, continuous and independent of the retained field. -/
theorem conditionalDensity_response_bound {s : ℝ} (hs : 0<s)
    (Q : ι→C(X,ℍ)) (hQ : ∀i x,‖Q i x‖≤1) (A : C(X,ℝ)) (hA : ∀x,0<A x)
    (w : List (ι×Frame)) (hw : w.length≤4) (V : ι→SU2) (x : X) :
    |realResponse (fun W=>conditionalDensity μ s Q A W x) w V|≤
      quotientCoefficient w.length*responseScale s ^w.length*conditionalDensity μ s Q A V x := by
  apply quotient_response_bound (fun W=>A x*productDensity s (fun i=>Q i x) W)
    (mixtureDensity μ s Q A)
    (const_mul_wordDifferentiable _ (product_wordDifferentiable hs _) (A x))
    (mixture_wordDifferentiable μ hs Q A) (mixtureDensity_pos μ s Q A hA)
    (responseScale_pos hs.le).le (mul_pos (hA x) (productDensity_pos _ _ _)).le V _ _ w hw
  · intro v hv
    rw [realResponse_const_mul _ (product_wordDifferentiable hs _) (A x) v hv,abs_mul,abs_of_pos (hA x)]
    exact (mul_le_mul_of_nonneg_left (product_response_bound hs _ (fun i=>hQ i x) v hv V)
      (hA x).le).trans_eq (by ring)
  · intro v hv
    exact mixture_response_bound μ hs Q hQ A (fun x=>(hA x).le) v hv V


/-- An undifferentiated input insertion retains its actual normalized mass. -/
theorem conditionalDensity_mark_response {s : ℝ} (hs : 0<s)
    (Q : ι→C(X,ℍ)) (hQ : ∀i x,‖Q i x‖≤1) (A : C(X,ℝ)) (hA : ∀x,0<A x)
    (B : C(X,ℝ)) (hB : ∀x,0≤B x) (w : List (ι×Frame)) (hw : w.length≤4) (V : ι→SU2) :
    (∫x,B x*|realResponse (fun W=>conditionalDensity μ s Q A W x) w V| ∂μ)≤
      quotientCoefficient w.length*responseScale s ^w.length*
        (∫x,B x*conditionalDensity μ s Q A V x ∂μ) := by
  let C:=quotientCoefficient w.length*responseScale s ^w.length
  have hc := (B.continuous.mul (continuous_conditionalDensity_input μ s Q A V)).const_mul C
  have hh := integral_mono_of_nonneg (ae_of_all _ (fun x=>mul_nonneg (hB x) (abs_nonneg _)))
    (hc.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)) (ae_of_all _ (fun x=>by
      have h:=mul_le_mul_of_nonneg_left (conditionalDensity_response_bound μ hs Q hQ A hA w hw V x) (hB x)
      exact h.trans_eq (by dsimp only [C,Pi.mul_apply];ring)))
  simpa only [Pi.mul_apply,integral_const_mul,C] using hh


/-- The true derivative of a transported nonnegative input mark, with
all derivatives of the actual conditional normalizer retained. -/
theorem transported_mark_response_bound {s : ℝ} (hs : 0<s)
    (Q : ι→C(X,ℍ)) (hQ : ∀i x,‖Q i x‖≤1) (A : C(X,ℝ)) (hA : ∀x,0<A x)
    (B : C(X,ℝ)) (hB : ∀x,0≤B x) (w : List (ι×Frame)) (hw : w.length≤4) (V : ι→SU2) :
    |realResponse (fun W=>mixtureDensity μ s Q (A*B) W/mixtureDensity μ s Q A W) w V|≤
      quotientCoefficient w.length*responseScale s ^w.length*
        (mixtureDensity μ s Q (A*B) V/mixtureDensity μ s Q A V) := by
  have hAB (x : X) : 0≤(A*B) x := mul_nonneg (hA x).le (hB x)
  apply quotient_response_bound _ _ (mixture_wordDifferentiable μ hs Q (A*B))
    (mixture_wordDifferentiable μ hs Q A) (mixtureDensity_pos μ s Q A hA)
    (responseScale_pos hs.le).le
    (integral_nonneg (fun x=>mul_nonneg (hAB x) (productDensity_pos _ _ _).le)) V _ _ w hw
  · intro v hv
    exact mixture_response_bound μ hs Q hQ (A*B) hAB v hv V
  · intro v hv
    exact mixture_response_bound μ hs Q hQ A (fun x=>(hA x).le) v hv V

omit [DecidableEq ι] [CompactSpace X] [Nonempty X] [BorelSpace X] [IsProbabilityMeasure μ] in
theorem transported_mark_eq (s : ℝ) (Q : ι→C(X,ℍ)) (A B : C(X,ℝ)) (V : ι→SU2) :
    mixtureDensity μ s Q (A*B) V/mixtureDensity μ s Q A V=
      ∫x,B x*conditionalDensity μ s Q A V x ∂μ := by
  simp only [conditionalDensity,mixtureDensity,ContinuousMap.mul_apply]
  rw [← integral_div]
  apply integral_congr_ae
  exact ae_of_all _ (fun x=>by ring)


lemma continuous_conditionalDensity_response {s : ℝ} (hs : 0<s)
    (Q : ι→C(X,ℍ)) (A : C(X,ℝ)) (hA : ∀x,0<A x)
    (w : List (ι×Frame)) (hw : w.length≤4) (V : ι→SU2) :
    Continuous (fun x=>realResponse (fun W=>conditionalDensity μ s Q A W x) w V) := by
  let Z:=mixtureDensity μ s Q A
  let F (x : X) (W : ι→SU2):=A x*productDensity s (fun i=>Q i x) W
  have hF (x : X) : WordDifferentiable (F x) :=
    const_mul_wordDifferentiable _ (product_wordDifferentiable hs _) (A x)
  have hZ : WordDifferentiable Z := mixture_wordDifferentiable μ hs Q A
  have hZp : ∀V,0<Z V := mixtureDensity_pos μ s Q A hA
  have hn (v : List (ι×Frame)) (hv : v.length≤4) :
      Continuous (fun x=>normalizedResponse (F x) Z v V) := by
    simp only [normalizedResponse,F,realResponse_const_mul _ (product_wordDifferentiable hs _) _ v hv]
    have hc := (continuous_product_response hs Q v hv).comp
      ((continuous_id : Continuous (fun x:X=>x)).prodMk (continuous_const : Continuous (fun _ : X=>V)))
    exact (A.continuous.mul hc).div_const _
  change Continuous (fun x=>realResponse (fun U=>F x U/Z U) w V)
  rcases w with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,w⟩⟩⟩⟩⟩
  · exact continuous_conditionalDensity_input μ s Q A V
  · simp_rw [quotient_response1 _ Z (hF _) hZ hZp a V]
    exact continuous_jet1 (fun x w=>normalizedResponse (F x) Z w V)
      (fun (_:X) w=>normalizedResponse Z Z w V) (fun v hv=>hn v (by omega))
      (fun _ _=>continuous_const) a
  · simp_rw [quotient_response2 _ Z (hF _) hZ hZp a b V]
    exact continuous_jet2 (fun x w=>normalizedResponse (F x) Z w V)
      (fun (_:X) w=>normalizedResponse Z Z w V) (fun v hv=>hn v (by omega))
      (fun _ _=>continuous_const) a b
  · simp_rw [quotient_response3 _ Z (hF _) hZ hZp a b c V]
    exact continuous_jet3 (fun x w=>normalizedResponse (F x) Z w V)
      (fun (_:X) w=>normalizedResponse Z Z w V) (fun v hv=>hn v (by omega))
      (fun _ _=>continuous_const) a b c
  · simp_rw [quotient_response4 _ Z (hF _) hZ hZp a b c d V]
    exact continuous_jet4 (fun x w=>normalizedResponse (F x) Z w V)
      (fun (_:X) w=>normalizedResponse Z Z w V) (fun v hv=>hn v (by omega))
      (fun _ _=>continuous_const) a b c d
  · simp only [List.length_cons] at hw
    omega

theorem integrable_conditionalDensity_response {s : ℝ} (hs : 0<s)
    (Q : ι→C(X,ℍ)) (A : C(X,ℝ)) (hA : ∀x,0<A x)
    (w : List (ι×Frame)) (hw : w.length≤4) (V : ι→SU2) :
    Integrable (fun x=>realResponse (fun W=>conditionalDensity μ s Q A W x) w V) μ :=
  (continuous_conditionalDensity_response μ hs Q A hA w hw V).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem conditionalDensity_response_L1 {s : ℝ} (hs : 0<s)
    (Q : ι→C(X,ℍ)) (hQ : ∀i x,‖Q i x‖≤1) (A : C(X,ℝ)) (hA : ∀x,0<A x)
    (w : List (ι×Frame)) (hw : w.length≤4) (V : ι→SU2) :
    (∫x,|realResponse (fun W=>conditionalDensity μ s Q A W x) w V| ∂μ)≤
      quotientCoefficient w.length*responseScale s ^w.length := by
  have hc := (continuous_conditionalDensity_input μ s Q A V).const_mul
    (quotientCoefficient w.length*responseScale s ^w.length)
  have hh := integral_mono ((integrable_conditionalDensity_response μ hs Q A hA w hw V).abs)
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (conditionalDensity_response_bound μ hs Q hQ A hA w hw V)
  simpa only [integral_const_mul,integral_conditionalDensity μ s Q A hA V,mul_one] using hh

/-- The frozen kernel parameter is four times the starting coupling. This
estimate uses the window `β₀ ≤ 2 * β`; it does not replace `β₀` by `β`. -/
theorem conditionalDensity_response_four_thermal {β₀ β : ℝ} (hβ : 1≤β) (hβ₀ : 0<β₀)
    (hwindow : β₀≤2*β) (Q : ι→C(X,ℍ)) (hQ : ∀i x,‖Q i x‖≤1)
    (A : C(X,ℝ)) (hA : ∀x,0<A x) (w : List (ι×Frame)) (hw : w.length=4) (V : ι→SU2) :
    ((∫x,|realResponse (fun W=>conditionalDensity μ (4*β₀) Q A W x) w V| ∂μ)/β^2)≤
      251942400*β^2 := by
  have hC : responseScale (4*β₀)≤36*β := by unfold responseScale;linarith only [hwindow,hβ]
  have hp := pow_le_pow_left₀ (responseScale_pos (by positivity : 0≤4*β₀)).le hC 4
  have hh:=conditionalDensity_response_L1 μ (by positivity : 0<4*β₀) Q hQ A hA w hw.le V
  rw [hw] at hh
  change _≤150*responseScale (4*β₀)^4 at hh
  apply (div_le_div_of_nonneg_right hh (sq_nonneg β)).trans
  apply (div_le_iff₀ (sq_pos_of_pos (by linarith only [hβ] : 0<β))).mpr
  nlinarith only [hp]

end Mixture


open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonAveragedBlock
open WilsonGeneratedFisher WilsonReferenceBoundaryLocality

/-- The actual conditional density after a finite positive generated prefix.
The derivatives are in the next retained field. -/
theorem chain_conditional_response_bound {s : ℝ} (hs : 0<s) (n j : ℕ)
    (A : C(Field (scaleIndex (doubleIndex n) j),ℝ)) (hA : ∀U,0<A U)
    (w : List (Link 4 n×Frame)) (hw : w.length≤4) (V : Field n) (U : Field (doubleIndex n)) :
    |realResponse (fun W=>SU2WilsonAveragedChain.density (doubleIndex n) s j A U*
      SU2WilsonAveragedBlock.density n s (W,U)/
        coarseDensity n s (SU2WilsonAveragedChain.density (doubleIndex n) s j A) W) w V|≤
      quotientCoefficient w.length*responseScale s^w.length*
        (SU2WilsonAveragedChain.density (doubleIndex n) s j A U*
          SU2WilsonAveragedBlock.density n s (V,U)/
            coarseDensity n s (SU2WilsonAveragedChain.density (doubleIndex n) s j A) V) := by
  let Q (l : Link 4 n) : C(Field (doubleIndex n),ℍ):=
    ⟨fun U=>SU2WilsonAveragedPaths.mean U l,SU2WilsonAveragedPaths.continuous_mean l⟩
  exact conditionalDensity_response_bound volume hs Q
    (fun l U=>SU2WilsonAveragedPaths.norm_mean_le U l) _
    (SU2WilsonAveragedChain.density_pos _ _ _ _ hA) w hw V U

/-- Complete winding reference and exact normalized kernel, with the same
regional Haar denominator as the exterior comparison. -/
theorem reference_conditional_response_bound {n : ℕ} (j : ℕ) (β : ℝ) {s : ℝ} (hs : 0<s)
    (S : Finset (Link 4 (doubleIndex n))) (ξ : Field (doubleIndex n))
    (w : List (Link 4 n×Frame)) (hw : w.length≤4) (V : Field n) (u : S→SU2) :
    |realResponse (fun W=>conditionalWeight n j β s W S ξ u /
      (∫v : S→SU2,conditionalWeight n j β s W S ξ v)) w V|≤
      quotientCoefficient w.length*responseScale s^w.length*
        (conditionalWeight n j β s V S ξ u /
          (∫v : S→SU2,conditionalWeight n j β s V S ξ v)) := by
  let Q (l : Link 4 n) : C(S→SU2,ℍ):=
    ⟨fun v=>SU2WilsonAveragedPaths.mean (Function.updateFinset ξ S v) l,
      (SU2WilsonAveragedPaths.continuous_mean l).comp
        (WilsonPinnedIntegral.continuous_updateFinset ξ S)⟩
  have hh := conditionalDensity_response_bound volume hs Q
    (fun l v=>SU2WilsonAveragedPaths.norm_mean_le _ l)
    (referenceWeight j β S ξ) (referenceWeight_pos j β S ξ) w hw V u
  simpa only [conditionalDensity,mixtureDensity,conditionalWeight_eq,
    productDensity,SU2WilsonAveragedBlock.density,Q,ContinuousMap.coe_mk] using hh

/-- Retained fourth-response cost of the complete regional reference, on
full Haar space and including derivatives of its regional denominator. -/
theorem reference_conditional_four_L1 {n : ℕ} (j : ℕ) (βref : ℝ) {β₀ β : ℝ}
    (hβ : 1≤β) (hβ₀ : 0<β₀) (hwindow : β₀≤2*β)
    (S : Finset (Link 4 (doubleIndex n))) (ξ : Field (doubleIndex n))
    (w : List (Link 4 n×Frame)) (hw : w.length=4) (V : Field n) :
    ((∫u : S→SU2,|realResponse (fun W=>conditionalWeight n j βref (4*β₀) W S ξ u /
      (∫v : S→SU2,conditionalWeight n j βref (4*β₀) W S ξ v)) w V|)/β^2)≤
        251942400*β^2 := by
  let Q (l : Link 4 n) : C(S→SU2,ℍ):=
    ⟨fun v=>SU2WilsonAveragedPaths.mean (Function.updateFinset ξ S v) l,
      (SU2WilsonAveragedPaths.continuous_mean l).comp
        (WilsonPinnedIntegral.continuous_updateFinset ξ S)⟩
  have hh := conditionalDensity_response_four_thermal volume hβ hβ₀ hwindow Q
    (fun l v=>SU2WilsonAveragedPaths.norm_mean_le _ l)
    (referenceWeight j βref S ξ) (referenceWeight_pos j βref S ξ) w hw V
  simpa only [conditionalDensity,mixtureDensity,conditionalWeight_eq,
    productDensity,SU2WilsonAveragedBlock.density,Q,ContinuousMap.coe_mk] using hh

end Mettapedia.QuantumTheory.YangMills.WilsonNormalizedResponse
