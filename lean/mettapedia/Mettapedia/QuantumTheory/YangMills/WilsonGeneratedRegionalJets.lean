/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonPinnedIntegral
import Mettapedia.QuantumTheory.YangMills.WilsonGeneratedFisher
import Mettapedia.QuantumTheory.YangMills.WilsonKernelPatternResponse
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedChain

/-!
# Regional responses of the actual generated prior

For the normalized SU(2) output kernel, every ordered word of at most four
left rotations has absolute response at most [4(s+1)]^length times the kernel.
Product kernels and their positive continuous mixtures satisfy the same
pointwise estimate, including mixed links, repeated links and all contacts.

The exact final Haar integration after any finite positive integration history
therefore has this bound with no derivative assumption on the earlier density
and no factor depending on history depth or volume. Regional insertions retain
an arbitrary nonnegative continuous weight and their prescribed positive
normalizer. Only the generated-prior factor is differentiated.

At s=4*betaStart, 1<=beta and betaStart<=2*beta, the fourth response divided by
beta^2 costs at most 36^4*beta^2 times the undifferentiated regional integral.
A separate elementary estimate absorbs polynomial response and support costs
in half of a given exponential bad-region price, using one logarithmic window.

These are response estimates, not a proof of that regional price. Derivatives
of a field-dependent reference denominator or cutoff are not included in the
regional insertion theorem. No generated source induction, connected activity
norm, spatial decay or signed curvature reserve follows by dropping these
remaining terms.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open MeasureTheory Finset
open scoped Quaternion Topology Classical
namespace Mettapedia.QuantumTheory.YangMills.WilsonGeneratedRegionalJets
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedKernel
open WilsonKernelOutputResponse WilsonKernelBirthResponse WilsonKernelPatternResponse WilsonOrderedLie

def responseScale (s : ℝ) : ℝ := 4*(s+1)
lemma responseScale_pos {s : ℝ} (hs : 0≤s) : 0<responseScale s := by
  unfold responseScale
  linarith

lemma rho_word_bound {s : ℝ} (hs : 0≤s) (q : ℍ) (hq : ‖q‖≤1)
    (w : List Frame) (hw : w.length≤4) (v : SU2) :
    |outputWord w (rho s q) v|≤responseScale s ^ w.length * rho s q v := by
  have hm (u : SU2) : |mark s u q v|≤s := mark_bound hs u q hq v
  rcases w with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,w⟩⟩⟩⟩⟩
  · simp only [outputWord,List.foldl_nil,List.length_nil,pow_zero,one_mul,abs_of_pos (rho_pos s q v),le_refl]
  · change |response1 s q a v|≤responseScale s^1*rho s q v
    rw [response1_eq,abs_mul,abs_of_pos (rho_pos s q v),mul_comm (responseScale s^1)]
    apply mul_le_mul_of_nonneg_left _ (rho_pos s q v).le
    have h0 : |mark s (a.1) q v|≤s^1 := by
      try simp only [abs_mul]
      simpa only [pow_one] using hm _
    calc
      _≤|mark s (a.1) q v| := by
        rfl
      _≤s^1 := by gcongr
      _≤responseScale s^1 := by
        unfold responseScale
        nlinarith only [hs,sq_nonneg s,mul_nonneg hs (sq_nonneg s),sq_nonneg (s^2)]
  · change |response2 s q a b v|≤responseScale s^2*rho s q v
    rw [response2_eq,abs_mul,abs_of_pos (rho_pos s q v),mul_comm (responseScale s^2)]
    apply mul_le_mul_of_nonneg_left _ (rho_pos s q v).le
    have h0 : |mark s (a.1) q v*mark s (b.1) q v|≤s^2 := by
      try simp only [abs_mul]
      calc
        _≤s*s := by gcongr <;> exact hm _
        _=_ := by ring
    have h1 : |mark s (a.1*b.1) q v|≤s^1 := by
      try simp only [abs_mul]
      simpa only [pow_one] using hm _
    calc
      _≤|mark s (a.1) q v*mark s (b.1) q v|+|mark s (a.1*b.1) q v| := by
        repeat
          first
          | exact le_rfl
          | apply (abs_add_le _ _).trans; apply add_le_add
      _≤s^2+s^1 := by gcongr
      _≤responseScale s^2 := by
        unfold responseScale
        nlinarith only [hs,sq_nonneg s,mul_nonneg hs (sq_nonneg s),sq_nonneg (s^2)]
  · change |response3 s q a b c v|≤responseScale s^3*rho s q v
    rw [response3_eq,abs_mul,abs_of_pos (rho_pos s q v),mul_comm (responseScale s^3)]
    apply mul_le_mul_of_nonneg_left _ (rho_pos s q v).le
    have h0 : |mark s (a.1) q v*mark s (b.1) q v*mark s (c.1) q v|≤s^3 := by
      try simp only [abs_mul]
      calc
        _≤s*s*s := by gcongr <;> exact hm _
        _=_ := by ring
    have h1 : |mark s (a.1*b.1) q v*mark s (c.1) q v|≤s^2 := by
      try simp only [abs_mul]
      calc
        _≤s*s := by gcongr <;> exact hm _
        _=_ := by ring
    have h2 : |mark s (a.1*c.1) q v*mark s (b.1) q v|≤s^2 := by
      try simp only [abs_mul]
      calc
        _≤s*s := by gcongr <;> exact hm _
        _=_ := by ring
    have h3 : |mark s (a.1) q v*mark s (b.1*c.1) q v|≤s^2 := by
      try simp only [abs_mul]
      calc
        _≤s*s := by gcongr <;> exact hm _
        _=_ := by ring
    have h4 : |mark s (a.1*b.1*c.1) q v|≤s^1 := by
      try simp only [abs_mul]
      simpa only [pow_one] using hm _
    calc
      _≤|mark s (a.1) q v*mark s (b.1) q v*mark s (c.1) q v|+|mark s (a.1*b.1) q v*mark s (c.1) q v|+|mark s (a.1*c.1) q v*mark s (b.1) q v|+|mark s (a.1) q v*mark s (b.1*c.1) q v|+|mark s (a.1*b.1*c.1) q v| := by
        repeat
          first
          | exact le_rfl
          | apply (abs_add_le _ _).trans; apply add_le_add
      _≤s^3+s^2+s^2+s^2+s^1 := by gcongr
      _≤responseScale s^3 := by
        unfold responseScale
        nlinarith only [hs,sq_nonneg s,mul_nonneg hs (sq_nonneg s),sq_nonneg (s^2)]
  · change |response4 s q a b c d v|≤responseScale s^4*rho s q v
    rw [response4_eq,abs_mul,abs_of_pos (rho_pos s q v),mul_comm (responseScale s^4)]
    apply mul_le_mul_of_nonneg_left _ (rho_pos s q v).le
    have h0 : |mark s (a.1) q v*mark s (b.1) q v*mark s (c.1) q v*mark s (d.1) q v|≤s^4 := by
      try simp only [abs_mul]
      calc
        _≤s*s*s*s := by gcongr <;> exact hm _
        _=_ := by ring
    have h1 : |mark s (a.1*b.1) q v*mark s (c.1) q v*mark s (d.1) q v|≤s^3 := by
      try simp only [abs_mul]
      calc
        _≤s*s*s := by gcongr <;> exact hm _
        _=_ := by ring
    have h2 : |mark s (a.1*c.1) q v*mark s (b.1) q v*mark s (d.1) q v|≤s^3 := by
      try simp only [abs_mul]
      calc
        _≤s*s*s := by gcongr <;> exact hm _
        _=_ := by ring
    have h3 : |mark s (a.1) q v*mark s (b.1*c.1) q v*mark s (d.1) q v|≤s^3 := by
      try simp only [abs_mul]
      calc
        _≤s*s*s := by gcongr <;> exact hm _
        _=_ := by ring
    have h4 : |mark s (a.1*b.1*c.1) q v*mark s (d.1) q v|≤s^2 := by
      try simp only [abs_mul]
      calc
        _≤s*s := by gcongr <;> exact hm _
        _=_ := by ring
    have h5 : |mark s (a.1*d.1) q v*mark s (b.1) q v*mark s (c.1) q v|≤s^3 := by
      try simp only [abs_mul]
      calc
        _≤s*s*s := by gcongr <;> exact hm _
        _=_ := by ring
    have h6 : |mark s (a.1) q v*mark s (b.1*d.1) q v*mark s (c.1) q v|≤s^3 := by
      try simp only [abs_mul]
      calc
        _≤s*s*s := by gcongr <;> exact hm _
        _=_ := by ring
    have h7 : |mark s (a.1) q v*mark s (b.1) q v*mark s (c.1*d.1) q v|≤s^3 := by
      try simp only [abs_mul]
      calc
        _≤s*s*s := by gcongr <;> exact hm _
        _=_ := by ring
    have h8 : |mark s (a.1*b.1*d.1) q v*mark s (c.1) q v|≤s^2 := by
      try simp only [abs_mul]
      calc
        _≤s*s := by gcongr <;> exact hm _
        _=_ := by ring
    have h9 : |mark s (a.1*b.1) q v*mark s (c.1*d.1) q v|≤s^2 := by
      try simp only [abs_mul]
      calc
        _≤s*s := by gcongr <;> exact hm _
        _=_ := by ring
    have h10 : |mark s (a.1*c.1*d.1) q v*mark s (b.1) q v|≤s^2 := by
      try simp only [abs_mul]
      calc
        _≤s*s := by gcongr <;> exact hm _
        _=_ := by ring
    have h11 : |mark s (a.1*c.1) q v*mark s (b.1*d.1) q v|≤s^2 := by
      try simp only [abs_mul]
      calc
        _≤s*s := by gcongr <;> exact hm _
        _=_ := by ring
    have h12 : |mark s (a.1*d.1) q v*mark s (b.1*c.1) q v|≤s^2 := by
      try simp only [abs_mul]
      calc
        _≤s*s := by gcongr <;> exact hm _
        _=_ := by ring
    have h13 : |mark s (a.1) q v*mark s (b.1*c.1*d.1) q v|≤s^2 := by
      try simp only [abs_mul]
      calc
        _≤s*s := by gcongr <;> exact hm _
        _=_ := by ring
    have h14 : |mark s (a.1*b.1*c.1*d.1) q v|≤s^1 := by
      try simp only [abs_mul]
      simpa only [pow_one] using hm _
    calc
      _≤|mark s (a.1) q v*mark s (b.1) q v*mark s (c.1) q v*mark s (d.1) q v|+|mark s (a.1*b.1) q v*mark s (c.1) q v*mark s (d.1) q v|+|mark s (a.1*c.1) q v*mark s (b.1) q v*mark s (d.1) q v|+|mark s (a.1) q v*mark s (b.1*c.1) q v*mark s (d.1) q v|+|mark s (a.1*b.1*c.1) q v*mark s (d.1) q v|+|mark s (a.1*d.1) q v*mark s (b.1) q v*mark s (c.1) q v|+|mark s (a.1) q v*mark s (b.1*d.1) q v*mark s (c.1) q v|+|mark s (a.1) q v*mark s (b.1) q v*mark s (c.1*d.1) q v|+|mark s (a.1*b.1*d.1) q v*mark s (c.1) q v|+|mark s (a.1*b.1) q v*mark s (c.1*d.1) q v|+|mark s (a.1*c.1*d.1) q v*mark s (b.1) q v|+|mark s (a.1*c.1) q v*mark s (b.1*d.1) q v|+|mark s (a.1*d.1) q v*mark s (b.1*c.1) q v|+|mark s (a.1) q v*mark s (b.1*c.1*d.1) q v|+|mark s (a.1*b.1*c.1*d.1) q v| := by
        repeat
          first
          | exact le_rfl
          | apply (abs_add_le _ _).trans; apply add_le_add
      _≤s^4+s^3+s^3+s^3+s^2+s^3+s^3+s^3+s^2+s^2+s^2+s^2+s^2+s^2+s^1 := by gcongr
      _≤responseScale s^4 := by
        unfold responseScale
        nlinarith only [hs,sq_nonneg s,mul_nonneg hs (sq_nonneg s),sq_nonneg (s^2)]
  · simp only [List.length_cons] at hw
    omega


open WilsonGeneratedFisher
section Product
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma empty_pattern (s : ℝ) (Q : ι→ℍ) : patternDensity s 1 Q ∅=productDensity s Q := by
  funext V
  simp only [patternDensity,patternFactor,Finset.notMem_empty,ite_false,productDensity]

lemma product_response {s : ℝ} (hs : 0<s) (Q : ι→ℍ)
    (w : List (ι×Frame)) (hw : w.length≤4) (V : ι→SU2) :
    realResponse (productDensity s Q) w V=∏i,outputWord (atLink w i) (rho s (Q i)) (V i) := by
  simpa only [empty_pattern,patternFactor,Finset.notMem_empty,ite_false] using
    patternDensity_response hs.ne' (one_ne_zero : (1:ℝ)≠0) Q ∅ w hw V

lemma product_response_bound {s : ℝ} (hs : 0<s) (Q : ι→ℍ) (hQ : ∀i,‖Q i‖≤1)
    (w : List (ι×Frame)) (hw : w.length≤4) (V : ι→SU2) :
    |realResponse (productDensity s Q) w V|≤responseScale s ^ w.length * productDensity s Q V := by
  rw [product_response hs Q w hw,Finset.abs_prod]
  calc
    _≤∏i,responseScale s ^ (atLink w i).length * rho s (Q i) (V i) :=
      Finset.prod_le_prod₀ (fun _ _=>abs_nonneg _) (fun i _=>
        rho_word_bound hs.le (Q i) (hQ i) _ ((atLink_length w i).trans hw) _)
    _=_ := by
      rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,sum_atLink_length]
      rfl

end Product

section Mixture
variable {X ι : Type} [Fintype ι] [DecidableEq ι]
  [TopologicalSpace X] [CompactSpace X] [Nonempty X]
  [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsFiniteMeasure μ]

lemma mixture_response {s : ℝ} (hs : 0<s) (Q : ι→C(X,ℍ)) (A : C(X,ℝ))
    (w : List (ι×Frame)) (hw : w.length≤4) (V : ι→SU2) :
    realResponse (fun W=>∫x,A x*productDensity s (fun i=>Q i x) W ∂μ) w V=
      ∫x,A x*realResponse (productDensity s (fun i=>Q i x)) w V ∂μ := by
  simpa only [empty_pattern] using
    mixture_pattern_response μ hs.ne' (one_ne_zero : (1:ℝ)≠0) Q A ∅ w hw V

omit [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X] in
lemma continuous_product_response {s : ℝ} (hs : 0<s) (Q : ι→C(X,ℍ))
    (w : List (ι×Frame)) (hw : w.length≤4) :
    Continuous (fun z : X×(ι→SU2)=>realResponse (productDensity s (fun i=>Q i z.1)) w z.2) := by
  simpa only [empty_pattern] using
    continuous_pattern_response hs.ne' (one_ne_zero : (1:ℝ)≠0) Q ∅ w hw

/-- Full pointwise control, including derivatives on different or repeated links.
The positive input is arbitrary; it need not have derivative bounds. -/
theorem mixture_response_bound {s : ℝ} (hs : 0<s) (Q : ι→C(X,ℍ))
    (hQ : ∀i x,‖Q i x‖≤1) (A : C(X,ℝ)) (hA : ∀x,0≤A x)
    (w : List (ι×Frame)) (hw : w.length≤4) (V : ι→SU2) :
    |realResponse (fun W=>∫x,A x*productDensity s (fun i=>Q i x) W ∂μ) w V|≤
      responseScale s ^ w.length * (∫x,A x*productDensity s (fun i=>Q i x) V ∂μ) := by
  rw [mixture_response μ hs Q A w hw]
  have hc : Continuous (fun x : X=>realResponse (productDensity s (fun i=>Q i x)) w V) := by
    simp_rw [product_response hs _ w hw]
    apply continuous_finsetProd
    intro i _
    have hp : Continuous (fun x : X=>(Q i x,V i)) := (Q i).continuous.prodMk continuous_const
    have hh := (continuous_rho_word_joint s (atLink w i) ((atLink_length w i).trans hw)).comp hp
    exact hh
  have h0 : Continuous (fun x : X=>productDensity s (fun i=>Q i x) V) := by
    unfold productDensity
    apply continuous_finsetProd
    intro i _
    have hp : Continuous (fun x : X=>((s,Q i x),V i)) :=
      (continuous_const.prodMk (Q i).continuous).prodMk continuous_const
    have hh := continuous_rho.comp hp
    exact hh
  calc
    _≤∫x,|A x*realResponse (productDensity s (fun i=>Q i x)) w V| ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun x=>A x*realResponse (productDensity s (fun i=>Q i x)) w V)
    _≤∫x,responseScale s ^ w.length*(A x*productDensity s (fun i=>Q i x) V) ∂μ := by
      apply integral_mono
        ((A.continuous.mul hc).abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        ((continuous_const.mul (A.continuous.mul h0)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      intro x
      simp only [Pi.mul_apply]
      rw [abs_mul,abs_of_nonneg (hA x)]
      have h:=mul_le_mul_of_nonneg_left
        (product_response_bound hs (fun i=>Q i x) (fun i=>hQ i x) w hw V) (hA x)
      exact h.trans_eq (by ring)
    _=_ := integral_const_mul _ _

lemma continuous_mixture_response {s : ℝ} (hs : 0<s) (Q : ι→C(X,ℍ)) (A : C(X,ℝ))
    (w : List (ι×Frame)) (hw : w.length≤4) :
    Continuous (realResponse (fun W=>∫x,A x*productDensity s (fun i=>Q i x) W ∂μ) w) := by
  change Continuous (fun V=>realResponse (fun W=>∫x,A x*productDensity s (fun i=>Q i x) W ∂μ) w V)
  simp_rw [mixture_response μ hs Q A w hw]
  have hc : Continuous (fun z : (ι→SU2)×X=>A z.2*realResponse
      (productDensity s (fun i=>Q i z.2)) w z.1) := by
    have hp := (continuous_product_response hs Q w hw).comp continuous_swap
    exact (A.continuous.comp continuous_snd).mul hp
  have h:=continuous_parametric_integral_of_continuous (μ:=μ)
    (f:=fun V : ι→SU2=>fun x : X=>A x*realResponse (productDensity s (fun i=>Q i x)) w V)
    hc (s:=Set.univ) isCompact_univ
  simpa only [Measure.restrict_univ] using h

end Mixture

open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonAveragedBlock

/-- Exact final averaged integration after an arbitrary finite positive prefix.
No derivative of the prefix and no factor depending on its depth occurs. -/
theorem chain_response_bound {s : ℝ} (hs : 0<s) (n j : ℕ)
    (A : C(Field (scaleIndex (doubleIndex n) j),ℝ)) (hA : ∀U,0<A U)
    (w : List (Link 4 n×Frame)) (hw : w.length≤4) (V : Field n) :
    |realResponse (coarseDensity n s (SU2WilsonAveragedChain.density (doubleIndex n) s j A)) w V|≤
      responseScale s ^ w.length * coarseDensity n s
        (SU2WilsonAveragedChain.density (doubleIndex n) s j A) V := by
  let Q (l : Link 4 n) : C(Field (doubleIndex n),ℍ):=
    ⟨fun U=>SU2WilsonAveragedPaths.mean U l,SU2WilsonAveragedPaths.continuous_mean l⟩
  exact mixture_response_bound volume hs Q (fun l U=>SU2WilsonAveragedPaths.norm_mean_le U l)
    _ (fun U=>(SU2WilsonAveragedChain.density_pos _ _ _ _ hA U).le) w hw V


/-- An arbitrary nonnegative regional insertion and its prescribed positive
normalizer are retained. Only the generated-prior factor is differentiated. -/
theorem regional_prior_response {s : ℝ} (hs : 0<s) (n j : ℕ)
    (A : C(Field (scaleIndex (doubleIndex n) j),ℝ)) (hA : ∀U,0<A U)
    (S : Finset (Link 4 n)) (ξ : Field n) (B : C(S→SU2,ℝ)) (hB : ∀u,0≤B u)
    {Z : ℝ} (hZ : 0<Z) (w : List (Link 4 n×Frame)) (hw : w.length≤4) :
    (∫u : S→SU2,B u*|realResponse
      (coarseDensity n s (SU2WilsonAveragedChain.density (doubleIndex n) s j A)) w
      (Function.updateFinset ξ S u)|)/Z ≤
      responseScale s ^ w.length *
        ((∫u : S→SU2,B u*coarseDensity n s
          (SU2WilsonAveragedChain.density (doubleIndex n) s j A) (Function.updateFinset ξ S u))/Z) := by
  let F:=coarseDensity n s (SU2WilsonAveragedChain.density (doubleIndex n) s j A)
  let Q (l : Link 4 n) : C(Field (doubleIndex n),ℍ):=
    ⟨fun U=>SU2WilsonAveragedPaths.mean U l,SU2WilsonAveragedPaths.continuous_mean l⟩
  have hF : Continuous (realResponse F w) := continuous_mixture_response volume hs Q _ w hw
  have hp:=WilsonPinnedIntegral.continuous_updateFinset ξ S
  have hd:=hF.comp hp
  have hf:=F.continuous.comp hp
  have hi := integral_mono (μ := volume)
    ((B.continuous.mul hd.abs).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (((continuous_const : Continuous (fun _ : S → SU2 => responseScale s ^ w.length)).mul (B.continuous.mul hf)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun u=>by
      simp only [Pi.mul_apply]
      have h:=mul_le_mul_of_nonneg_left (chain_response_bound hs n j A hA w hw
        (Function.updateFinset ξ S u)) (hB u)
      exact h.trans_eq (by dsimp only [F, Function.comp_def]; ring))
  simp only [Pi.mul_apply,Function.comp_apply,integral_const_mul] at hi
  have h:=div_le_div_of_nonneg_right hi hZ.le
  simpa only [mul_div_assoc] using h

/-- Thermal normalization costs a polynomial in the current coupling, not
in the preceding depth. It can be charged at the birth of a bad region. -/
theorem regional_prior_response_four {β₀ β : ℝ} (hβ : 1≤β) (hβ₀ : 0<β₀)
    (hwindow : β₀≤2*β) (n j : ℕ)
    (A : C(Field (scaleIndex (doubleIndex n) j),ℝ)) (hA : ∀U,0<A U)
    (S : Finset (Link 4 n)) (ξ : Field n) (B : C(S→SU2,ℝ)) (hB : ∀u,0≤B u)
    {Z : ℝ} (hZ : 0<Z) (w : List (Link 4 n×Frame)) (hw : w.length=4) :
    ((∫u : S→SU2,B u*|realResponse
      (coarseDensity n (4*β₀) (SU2WilsonAveragedChain.density (doubleIndex n) (4*β₀) j A)) w
      (Function.updateFinset ξ S u)|)/Z)/β^2 ≤
      1679616*β^2 *
        ((∫u : S→SU2,B u*coarseDensity n (4*β₀)
          (SU2WilsonAveragedChain.density (doubleIndex n) (4*β₀) j A) (Function.updateFinset ξ S u))/Z) := by
  let F:=coarseDensity n (4*β₀) (SU2WilsonAveragedChain.density (doubleIndex n) (4*β₀) j A)
  let M:=(∫u : S→SU2,B u*F (Function.updateFinset ξ S u))/Z
  have hM : 0≤M:=div_nonneg (integral_nonneg (fun u=>mul_nonneg (hB u)
    (coarseDensity_pos n _ _ (SU2WilsonAveragedChain.density_pos _ _ _ _ hA) _).le)) hZ.le
  have hh:=regional_prior_response (show 0<4*β₀ by positivity) n j A hA S ξ B hB hZ w hw.le
  rw [hw] at hh
  have hc : responseScale (4*β₀)≤36*β:=by unfold responseScale;linarith
  have hc4:=pow_le_pow_left₀ (responseScale_pos (show 0≤4*β₀ by positivity)).le hc 4
  have hβp : 0<β:=by linarith
  have he : responseScale (4*β₀)^4 * M≤(1679616*β^2*M)*β^2:=by
    calc
      _ ≤ (36*β)^4*M := mul_le_mul_of_nonneg_right hc4 hM
      _ = _ := by ring
  apply (div_le_iff₀ (sq_pos_of_pos hβp)).mpr
  exact hh.trans he


/-- A polynomial response cost is absorbed once by the support margin and
half of an available exponential bad-region price. The mass estimate
supplying that price is a separate hypothesis. -/
theorem absorb_response_cost {M β a c p N m : ℝ}
    (hM : 0<M) (hβ : 0<β) (ha : 0<a) (hc : 0≤c) (hN : 0≤N) (hm : 1≤m)
    (hpay : Real.log M+2*Real.log β+4*Real.log (1+8/a)≤c*p^2/2) :
    M*β^2*(1+N)^4*Real.exp (-c*p^2*m) ≤
      Real.exp (a*N/2-c*p^2*m/2) := by
  have ha0 : a≠0:=ne_of_gt ha
  have hK : 0<1+8/a:=by positivity
  have hex : 1+a*N/8≤Real.exp (a*N/8):=by simpa only [add_comm] using Real.add_one_le_exp (a*N/8)
  have hx : 1+N≤(1+8/a)*Real.exp (a*N/8):=by
    have hh:=mul_le_mul_of_nonneg_left hex hK.le
    have he : (1+8/a)*(1+a*N/8)=1+N+8/a+a*N/8:=by field_simp;ring
    rw [he] at hh
    have : 0≤a*N/8:=by positivity
    have : 0≤8/a:=by positivity
    linarith
  have hp4:=pow_le_pow_left₀ (by linarith : 0≤1+N) hx 4
  have hid : M*β^2*((1+8/a)*Real.exp (a*N/8))^4*Real.exp (-c*p^2*m)=
      Real.exp (Real.log M+2*Real.log β+4*Real.log (1+8/a)+a*N/2-c*p^2*m):=by
    simp only [sub_eq_add_neg, Real.exp_add, mul_pow]
    have e2 := Real.exp_nat_mul (Real.log β) 2
    have e4 := Real.exp_nat_mul (Real.log (1+8/a)) 4
    have ex := Real.exp_nat_mul (a*N/8) 4
    norm_num only [Nat.cast_ofNat, Real.exp_log hβ, Real.exp_log hK] at e2 e4 ex
    rw [e2, e4, Real.exp_log hM, ←ex]
    rw [show (4:ℝ)*(a*N/8)=a*N/2 by ring]
    simp only [neg_mul]
    ring
  calc
    _≤M*β^2*((1+8/a)*Real.exp (a*N/8))^4*Real.exp (-c*p^2*m):=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp4 (by positivity)) (Real.exp_pos _).le
    _=_:=hid
    _≤_:=Real.exp_le_exp.mpr (by
      have hh:=mul_le_mul_of_nonneg_left hm (by positivity : 0≤c*p^2/2)
      nlinarith)


/-- One fixed logarithmic window pays the response cost at every coupling
beta >= 1 once its initial constant is chosen. -/
theorem logarithmic_window_payment {M a c p₀ β : ℝ}
    (hM : 1≤M) (ha : 0<a) (hβ : 1≤β)
    (hbase : Real.log M+4*Real.log (1+8/a)+2≤c*p₀^2/2) :
    Real.log M+2*Real.log β+4*Real.log (1+8/a)≤
      c*(p₀*(1+Real.log β)^2)^2/2 := by
  have hx : 0≤Real.log β:=Real.log_nonneg hβ
  have hK : 0≤Real.log M+4*Real.log (1+8/a):=by
    have h1:=Real.log_nonneg hM
    have hK1 : 1≤1+8/a := by
      have hh : 0≤8/a := by positivity
      linarith
    have h2:=Real.log_nonneg hK1
    positivity
  have hb : 2≤c*p₀^2/2:=by linarith
  have hp : 1+Real.log β≤(1+Real.log β)^4:=by
    nlinarith only [hx,sq_nonneg (Real.log β),mul_nonneg hx (sq_nonneg (Real.log β)),
      sq_nonneg ((Real.log β)^2)]
  have hh:=mul_le_mul_of_nonneg_left hp (show 0≤c*p₀^2/2 by linarith)
  have hh2:=mul_le_mul_of_nonneg_right hb hx
  nlinarith [hh,hh2]

end Mettapedia.QuantumTheory.YangMills.WilsonGeneratedRegionalJets
