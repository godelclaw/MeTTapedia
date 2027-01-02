/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonKernelBirthResponse
import Mettapedia.QuantumTheory.YangMills.WilsonOrderedLie

/-!
# Mixed output responses of actual kernel mismatch patterns

A selected set S inserts the complementary C4 mismatch cutoff in the
actual normalized product kernel; every other kernel factor remains.
Its ordered coordinate derivatives factor exactly into ordered one-link
responses. All contacts and repeated links are retained.

For beta_start >= 1, beta_start/2 <= beta <= beta_start, s = 4 beta_start,
delta = p^2/(8 beta), p^2 >= 512, any nonempty S and every ordered word w
of length at most four, the generated mismatch subdensity satisfies

  integral |D_w integral A(U) B_S(U,V) dmu(U)| dH(V)
    <= sqrt(beta)^|w| * exp(-p^2 |S|/16) * integral |A| dmu.

The word may act outside S. Differentiation through the actual finite
input measure is proved, with continuous signed amplitudes. No input
independence or convexity is assumed and no bad restriction is normalized.
Constants precede volume, current probability law, selected set, derivative
locations and unit frames. The implementing ordered-path mean and gauge
covariance are instantiated. Zero means are included.

This is a per-word Haar L1 estimate, not a spatially summed activity norm
or a regular-boundary supremum. It pays the kernel-mismatch branch.
Low-mean events, connected interfaces, fresh sourced partitions and the
actual generated-law signed reserve remain separate obligations.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open MeasureTheory Finset
open scoped Quaternion InnerProductSpace Topology
namespace Mettapedia.QuantumTheory.YangMills.WilsonKernelPatternResponse
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedKernel
open WilsonKernelOutputResponse WilsonKernelBirthResponse
private lemma ci {f : SU2→ℝ} (hf : Continuous f) : Integrable f volume :=
  CompactTransferGap.IntegralKernel.integrable_continuous_fun _ hf
private lemma two_abs_mul (x y : ℝ) : 2*|x*y|≤x^2+y^2:=by
  have hh:=sq_nonneg (|x|-|y|)
  rw [abs_mul]
  nlinarith only [hh,sq_abs x,sq_abs y]

private lemma four_abs_mul (x y z w : ℝ) : 4*|x*y*z*w|≤x^4+y^4+z^4+w^4:=by
  have h1:=two_abs_mul (x*y) (z*w)
  have h2:=sq_nonneg (x^2-y^2)
  have h3:=sq_nonneg (z^2-w^2)
  rw [show x*y*z*w=(x*y)*(z*w) by ring]
  nlinarith only [h1,h2,h3]

private lemma ci_weighted (s : ℝ) (q : ℍ) (f : SU2→ℝ) (hf : Continuous f) :
    Integrable (fun v=>f v*rho (s/2) q v) volume:=
  ci (hf.mul (continuous_rho_fixed (s/2) q))

private def halfL1 (s : ℝ) (q : ℍ) (f : SU2→ℝ) : ℝ:=∫v : SU2,|f v| *rho (s/2) q v

private lemma halfL1_const (s : ℝ) (q : ℍ) (c : ℝ) : halfL1 s q (fun _=>c)=|c|:=by
  simp only [halfL1,integral_const_mul,integral_rho,mul_one]

private lemma halfL1_contact {s : ℝ} (hs : 0≤s) (q : ℍ) (hq : ‖q‖≤1) (u : SU2)
    (f : SU2→ℝ) (hf : Continuous f) {C : ℝ} (hC : halfL1 s q f≤C) :
    halfL1 s q (fun v=>mark s u q v*f v)≤s*C:=by
  apply le_trans ?_ (mul_le_mul_of_nonneg_left hC hs)
  have h:=integral_mono
    (ci_weighted s q _ ((continuous_mark s u q).abs.mul hf.abs))
    (ci_weighted s q _ (hf.abs.const_mul s))
    (fun v=>mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mark_bound hs u q hq v) (abs_nonneg (f v))) (rho_pos (s/2) q v).le)
  simp only [abs_mul,halfL1] at h ⊢
  simpa only [Pi.mul_apply,mul_assoc,integral_const_mul] using h

private lemma halfL1_mark {s : ℝ} (hs : 0≤s) (q : ℍ) (hq : ‖q‖≤1) (u : SU2) :
    halfL1 s q (mark s u q)≤s:=by
  have h:=halfL1_contact hs q hq u (fun _=>1) continuous_const (le_of_eq (halfL1_const s q 1))
  simpa only [mul_one,abs_one] using h

private lemma score_second {s : ℝ} (hs : 0≤s) (q : ℍ) (hq : ‖q‖≤1) (a : Frame) :
    (∫v : SU2,mark s a.1 q v^2*rho (s/2) q v)≤2*s:=by
  have h:=half_evenMoment hs q hq a 1
  norm_num [momentBudget,←mark_generator] at h
  exact h

private lemma score_fourth {s : ℝ} (hs : 0≤s) (q : ℍ) (hq : ‖q‖≤1) (a : Frame) :
    (∫v : SU2,mark s a.1 q v^4*rho (s/2) q v)≤12*s^2:=by
  have h:=half_evenMoment hs q hq a 2
  norm_num [momentBudget,←mark_generator] at h
  exact h

private lemma halfL1_single {s : ℝ} (hs : 0<s) (q : ℍ) (hq : ‖q‖≤1) (a : Frame) :
    halfL1 s q (mark s a.1 q)≤2*Real.sqrt s:=by
  have he (v : SU2) : 2*Real.sqrt s*|mark s a.1 q v|≤mark s a.1 q v^2+s:=by
    nlinarith only [sq_nonneg (|mark s a.1 q v|-Real.sqrt s),sq_abs (mark s a.1 q v),Real.sq_sqrt hs.le]
  have h:=integral_mono (ci_weighted s q _ (by fun_prop)) (ci_weighted s q _ (by fun_prop))
    (fun v=>mul_le_mul_of_nonneg_right (he v) (rho_pos (s/2) q v).le)
  simp_rw [add_mul,mul_assoc] at h
  rw [integral_const_mul,integral_add (ci (by fun_prop)) (ci (by fun_prop)),
    integral_const_mul] at h
  simp only [integral_const_mul,integral_rho,mul_one] at h
  have h2:=score_second hs.le q hq a
  change 2*(Real.sqrt s*halfL1 s q (mark s a.1 q))≤_ at h
  nlinarith only [h,h2,Real.sq_sqrt hs.le,Real.sqrt_pos.mpr hs]

private lemma halfL1_pair {s : ℝ} (hs : 0≤s) (q : ℍ) (hq : ‖q‖≤1) (a b : Frame) :
    halfL1 s q (fun v=>mark s a.1 q v*mark s b.1 q v)≤2*s:=by
  have h:=integral_mono (ci_weighted s q _ (by fun_prop)) (ci_weighted s q _ (by fun_prop))
    (fun v=>mul_le_mul_of_nonneg_right (two_abs_mul (mark s a.1 q v) (mark s b.1 q v)) (rho_pos (s/2) q v).le)
  simp_rw [add_mul,mul_assoc] at h
  rw [integral_const_mul,integral_add (ci (by fun_prop)) (ci (by fun_prop))] at h
  change 2*halfL1 s q (fun v=>mark s a.1 q v*mark s b.1 q v)≤_ at h
  linarith only [h,score_second hs q hq a,score_second hs q hq b]

private lemma halfL1_triple {s : ℝ} (hs : 0<s) (q : ℍ) (hq : ‖q‖≤1) (a b c : Frame) :
    halfL1 s q (fun v=>mark s a.1 q v*mark s b.1 q v*mark s c.1 q v)≤10*s*Real.sqrt s:=by
  have he (v : SU2) :=four_abs_mul (mark s a.1 q v) (mark s b.1 q v) (mark s c.1 q v) (Real.sqrt s)
  have h:=integral_mono (ci_weighted s q _ (by fun_prop)) (ci_weighted s q _ (by fun_prop))
    (fun v=>mul_le_mul_of_nonneg_right (he v) (rho_pos (s/2) q v).le)
  have heq (v : SU2) :
      4*|mark s a.1 q v*mark s b.1 q v*mark s c.1 q v*Real.sqrt s| *rho (s/2) q v=
      (4*Real.sqrt s)*(|mark s a.1 q v*mark s b.1 q v*mark s c.1 q v| *rho (s/2) q v):=by
    rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg s)]
    ring
  simp_rw [heq,add_mul] at h
  rw [integral_const_mul,integral_add (ci (by fun_prop)) (ci (by fun_prop)),
    integral_add (ci (by fun_prop)) (ci (by fun_prop)),integral_add (ci (by fun_prop)) (ci (by fun_prop)),
    integral_const_mul] at h
  simp only [integral_rho,mul_one] at h
  have hh : (Real.sqrt s)^4=s^2:=by nlinarith only [Real.sq_sqrt hs.le]
  rw [hh] at h
  have h1:=score_fourth hs.le q hq a
  have h2:=score_fourth hs.le q hq b
  have h3:=score_fourth hs.le q hq c
  change 4*Real.sqrt s*halfL1 s q (fun v=>mark s a.1 q v*mark s b.1 q v*mark s c.1 q v)≤_ at h
  nlinarith only [h,h1,h2,h3,Real.sq_sqrt hs.le,Real.sqrt_pos.mpr hs]

private lemma halfL1_contact_single {s : ℝ} (hs : 0<s) (q : ℍ) (hq : ‖q‖≤1) (u : SU2) (a : Frame) :
    halfL1 s q (fun v=>mark s u q v*mark s a.1 q v)≤2*s*Real.sqrt s:=
  by simpa only [mul_assoc,mul_comm,mul_left_comm] using halfL1_contact hs.le q hq u _ (continuous_mark _ _ _) (halfL1_single hs q hq a)

def shortTerms (s : ℝ) (q : ℍ) (v : SU2) : List Frame → List (ℕ×ℝ)
  | [] => [(0,1)]
  | [a] => [(1,mark s a.1 q v)]
  | [a,b] => [(2,mark s a.1 q v*mark s b.1 q v),(1,mark s (a.1*b.1) q v)]
  | [a,b,c] =>
      [(3,mark s a.1 q v*mark s b.1 q v*mark s c.1 q v),
       (2,mark s (a.1*b.1) q v*mark s c.1 q v),
       (2,mark s (a.1*c.1) q v*mark s b.1 q v),
       (2,mark s a.1 q v*mark s (b.1*c.1) q v),
       (1,mark s (a.1*b.1*c.1) q v)]
  | _ => []

def shortEnvelope (s : ℝ) (q : ℍ) (w : List Frame) (v : SU2) : ℝ :=
  ((shortTerms s q v w).map (fun x=>|x.2|)).sum

lemma shortTerms_order (s : ℝ) (q : ℍ) (v : SU2) (w : List Frame)
    (t : ℕ×ℝ) (ht : t∈shortTerms s q v w) : t.1≤4 := by
  rcases w with _|⟨a,_|⟨b,_|⟨c,_|⟨d,w⟩⟩⟩⟩ <;>
    simp only [shortTerms,List.mem_cons,List.not_mem_nil,or_false] at ht
  all_goals first | contradiction | rcases ht with rfl|rfl|rfl|rfl|rfl <;> norm_num

lemma continuous_shortEnvelope (s : ℝ) (q : ℍ) (w : List Frame) :
    Continuous (shortEnvelope s q w) := by
  change Continuous (fun v=>shortEnvelope s q w v)
  rcases w with _|⟨a,_|⟨b,_|⟨c,_|⟨d,w⟩⟩⟩⟩ <;>
    simp only [shortEnvelope,shortTerms,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  all_goals fun_prop

lemma shortEnvelope_nonneg (s : ℝ) (q : ℍ) (w : List Frame) (v : SU2) :
    0≤shortEnvelope s q w v := by
  exact List.sum_nonneg (by intro x hx;obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hx;exact abs_nonneg _)

lemma outputWord_short (s : ℝ) (q : ℍ) (g : ℕ→SU2→ℝ)
    (hg : ∀k,k<4→∀(a : Frame)(v : SU2),
      HasDerivAt (fun t : ℝ=>g k (flow a t*v)) (g (k+1) v*mark s a.1 q v) 0)
    (w : List Frame) (hw : w.length≤3) (v : SU2) :
    outputWord w (g 0) v=((shortTerms s q v w).map (fun x=>g x.1 v*x.2)).sum := by
  rcases w with _|⟨a,_|⟨b,_|⟨c,_|⟨d,w⟩⟩⟩⟩
  · simp [outputWord,shortTerms]
  · simp [shortTerms,outputWord_one s q g hg]
  · rw [outputWord_two s q g hg]
    simp only [shortTerms,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    ring
  · rw [outputWord_three s q g hg]
    simp only [shortTerms,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    ring
  · simp only [List.length_cons] at hw;omega

lemma shortEnvelope_half_integral {s : ℝ} (hs : 1≤s) (q : ℍ) (hq : ‖q‖≤1)
    (w : List Frame) (hw : w.length≤3) :
    (∫v : SU2,shortEnvelope s q w v*rho (s/2) q v)≤34*(Real.sqrt s)^w.length := by
  have hs0 : 0<s:=by linarith only [hs]
  have hr : 1≤Real.sqrt s:=by nlinarith only [Real.sq_sqrt hs0.le,Real.sqrt_nonneg s,hs]
  have hsq:=Real.sq_sqrt hs0.le
  rcases w with _|⟨a,_|⟨b,_|⟨c,_|⟨d,w⟩⟩⟩⟩
  · simp [shortEnvelope,shortTerms,integral_rho]
  · simpa only [shortEnvelope,shortTerms,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      add_zero,List.length_cons,List.length_nil,Nat.zero_add,pow_one,halfL1] using
      (halfL1_single hs0 q hq a).trans (by nlinarith only [Real.sqrt_nonneg s])
  · simp only [shortEnvelope,shortTerms,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      add_zero,List.length_cons,List.length_nil,add_mul]
    rw [integral_add (ci (by fun_prop)) (ci (by fun_prop)),hsq]
    have h1:=halfL1_pair hs0.le q hq a b
    have h2:=halfL1_mark hs0.le q hq (a.1*b.1)
    dsimp only [halfL1] at h1 h2
    linarith only [h1,h2,hs0]
  · simp only [shortEnvelope,shortTerms,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      add_zero,List.length_cons,List.length_nil,add_mul]
    repeat' rw [integral_add (ci (by fun_prop)) (ci (by fun_prop))]
    have h1:=halfL1_triple hs0 q hq a b c
    have h2:=halfL1_contact_single hs0 q hq (a.1*b.1) c
    have h3:=halfL1_contact_single hs0 q hq (a.1*c.1) b
    have h4:=halfL1_contact_single hs0 q hq (b.1*c.1) a
    have h5:=halfL1_mark hs0.le q hq (a.1*b.1*c.1)
    dsimp only [halfL1] at h1 h2 h3 h4 h5
    rw [show (Real.sqrt s)^3=s*Real.sqrt s by rw [pow_succ,hsq]]
    simp only [mul_comm (mark s (b.1*c.1) q _)] at h4
    have ht:=mul_le_mul_of_nonneg_left hr hs0.le
    nlinarith only [h1,h2,h3,h4,h5,ht,mul_nonneg hs0.le (Real.sqrt_nonneg s)]
  · simp only [List.length_cons] at hw;omega

private lemma abs_list_weighted {ι : Type*} (xs : List ι) (f t : ι → ℝ) (B : ℝ)
    (h : ∀x∈xs,|f x|≤B) : |(xs.map (fun x=>f x*t x)).sum|≤B*(xs.map (fun x=>|t x|)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,mul_add]
    apply (abs_add_le _ _).trans
    exact add_le_add (by rw [abs_mul];exact mul_le_mul_of_nonneg_right (h x (by simp)) (abs_nonneg _))
      (ih (fun y hy=>h y (by simp [hy])))

lemma short_cutoff_bound {s δ : ℝ} (hδ : 1≤s*δ) (q : ℍ)
    (w : List Frame) (hw : w.length≤3) (v : SU2) :
    |outputWord w (cutoffKernelJet s δ q 0) v|≤32000000*rho s q v*shortEnvelope s q w v := by
  rw [outputWord_short s q (cutoffKernelJet s δ q) (hasDerivAt_cutoffKernelJet s δ q) w hw]
  unfold shortEnvelope
  exact abs_list_weighted (shortTerms s q v w) (fun t=>cutoffKernelJet s δ q t.1 v) Prod.snd (32000000*rho s q v)
    (fun t ht=>cutoffKernelJet_bound hδ q t.1 (shortTerms_order s q v w t ht) v)

lemma short_cutoff_zero {s δ : ℝ} (hs : 0<s) (hδ : 0<δ) (q : ℍ)
    (w : List Frame) (hw : w.length≤3) (v : SU2) (hv : ‖q‖-pairing v q≤δ) :
    outputWord w (cutoffKernelJet s δ q 0) v=0 := by
  rw [outputWord_short s q (cutoffKernelJet s δ q) (hasDerivAt_cutoffKernelJet s δ q) w hw]
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨t,ht,rfl⟩:=List.mem_map.mp hx
  rw [cutoffKernelJet_zero hs hδ q v hv t.1 (shortTerms_order s q v w t ht),zero_mul]

lemma continuous_short_cutoff (s δ : ℝ) (q : ℍ) (w : List Frame) (hw : w.length≤3) :
    Continuous (outputWord w (cutoffKernelJet s δ q 0)) := by
  have h0:=continuous_cutoffKernelJet s δ q 0 (by omega)
  have h1:=continuous_cutoffKernelJet s δ q 1 (by omega)
  have h2:=continuous_cutoffKernelJet s δ q 2 (by omega)
  have h3:=continuous_cutoffKernelJet s δ q 3 (by omega)
  change Continuous (fun v=>outputWord w (cutoffKernelJet s δ q 0) v)
  simp_rw [outputWord_short s q (cutoffKernelJet s δ q) (hasDerivAt_cutoffKernelJet s δ q) w hw]
  rcases w with _|⟨a,_|⟨b,_|⟨c,_|⟨d,w⟩⟩⟩⟩ <;>
    simp only [shortTerms,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  all_goals fun_prop

lemma short_cutoff_tail {s δ : ℝ} (hs : 1≤s) (hδ : 1≤s*δ) (q : ℍ) (hq : ‖q‖≤1)
    (w : List Frame) (hw : w.length≤3) :
    (∫v : SU2,|outputWord w (cutoffKernelJet s δ q 0) v|)≤
      1088000000*(Real.sqrt s)^w.length*Real.exp (8-s*δ/2) := by
  have hs0 : 0<s:=by linarith only [hs]
  have hd0 : 0<δ:=(mul_pos_iff_of_pos_left hs0).mp (by linarith only [hδ])
  have he (v : SU2) : |outputWord w (cutoffKernelJet s δ q 0) v|≤
      (32000000*Real.exp (-s*δ/2)*tiltRatio s q)*(shortEnvelope s q w v*rho (s/2) q v) := by
    have hen:=shortEnvelope_nonneg s q w v
    have hrn:=(rho_pos s q v).le
    by_cases hv : ‖q‖-pairing v q≤δ
    · rw [short_cutoff_zero hs0 hd0 q w hw v hv,abs_zero]
      exact mul_nonneg (mul_nonneg (by positivity) (tiltRatio_pos s q).le)
        (mul_nonneg hen (rho_pos (s/2) q v).le)
    · have hx : (1:ℝ)≤Real.exp (-s*δ/2)*Real.exp (s*(‖q‖-pairing v q)/2) := by
        rw [←Real.exp_add];apply Real.one_le_exp_iff.mpr
        have hh:=mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge hv)) hs0.le
        linarith only [hh]
      calc
        _≤32000000*rho s q v*shortEnvelope s q w v:=short_cutoff_bound hδ q w hw v
        _≤(Real.exp (-s*δ/2)*Real.exp (s*(‖q‖-pairing v q)/2))*
            (32000000*rho s q v*shortEnvelope s q w v):=by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hx (mul_nonneg (by positivity) hen)
        _=(32000000*Real.exp (-s*δ/2))*
            (Real.exp (s*(‖q‖-pairing v q)/2)*rho s q v)*shortEnvelope s q w v:=by ring
        _=_:=by rw [tilted_rho];ring
  have hi:=integral_mono (ci (continuous_short_cutoff s δ q w hw).abs)
    (ci (continuous_const.mul ((continuous_shortEnvelope s q w).mul (continuous_rho_fixed (s/2) q)))) he
  simp only [Pi.mul_apply] at hi
  rw [integral_const_mul] at hi
  have hmoment:=shortEnvelope_half_integral hs q hq w hw
  have hmult:=mul_le_mul_of_nonneg_left hmoment
    (mul_nonneg (by positivity) (tiltRatio_pos s q).le : 0≤32000000*Real.exp (-s*δ/2)*tiltRatio s q)
  apply (hi.trans hmult).trans
  have ht:=mul_le_mul_of_nonneg_left (tiltRatio_le hs0.le q)
    (by positivity : 0≤32000000*Real.exp (-s*δ/2)*(34*(Real.sqrt s)^w.length))
  calc
    _=32000000*Real.exp (-s*δ/2)*(34*(Real.sqrt s)^w.length)*tiltRatio s q:=by ring
    _≤32000000*Real.exp (-s*δ/2)*(34*(Real.sqrt s)^w.length)*Real.exp 8:=ht
    _=1088000000*(Real.sqrt s)^w.length*Real.exp (8-s*δ/2):=by
      rw [Real.exp_sub,show -s*δ/2= -(s*δ/2) by ring,Real.exp_neg]
      ring


lemma cutoff_word_tail {s δ : ℝ} (hs : 1≤s) (hδ : 1≤s*δ) (q : ℍ) (hq : ‖q‖≤1)
    (w : List Frame) (hw : w.length≤4) :
    (∫v : SU2,|outputWord w (cutoffKernelJet s δ q 0) v|)≤
      1088000000*(Real.sqrt s)^w.length*Real.exp (8-s*δ/2) := by
  by_cases h3 : w.length≤3
  · exact short_cutoff_tail hs hδ q hq w h3
  · rcases w with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,w⟩⟩⟩⟩⟩
    all_goals simp only [List.length_cons,List.length_nil] at hw h3 ⊢
    all_goals first | omega | skip
    have hr : (Real.sqrt s)^4=s^2:=by
      rw [show (4:ℕ)=2*2 by omega,pow_mul,Real.sq_sqrt (by linarith only [hs])]
    simpa only [hr] using cutoff_response4_tail hs hδ q hq a b c d

lemma continuous_outputWord (s : ℝ) (q : ℍ) (g : ℕ→SU2→ℝ)
    (hg : ∀k,k<4→∀(a : Frame)(v : SU2),
      HasDerivAt (fun t : ℝ=>g k (flow a t*v)) (g (k+1) v*mark s a.1 q v) 0)
    (hc : ∀k,k≤4→Continuous (g k)) (w : List Frame) (hw : w.length≤4) :
    Continuous (outputWord w (g 0)) := by
  have h0:=hc 0 (by omega);have h1:=hc 1 (by omega);have h2:=hc 2 (by omega)
  have h3:=hc 3 (by omega);have h4:=hc 4 (by omega)
  change Continuous (fun v=>outputWord w (g 0) v)
  rcases w with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,w⟩⟩⟩⟩⟩
  · exact h0
  · simp_rw [outputWord_one s q g hg];fun_prop
  · simp_rw [outputWord_two s q g hg];fun_prop
  · simp_rw [outputWord_three s q g hg];fun_prop
  · simp_rw [outputWord_four s q g hg];fun_prop
  · simp only [List.length_cons] at hw;omega

lemma differentiableAt_outputWord (s : ℝ) (q : ℍ) (g : ℕ→SU2→ℝ)
    (hg : ∀k,k<4→∀(a : Frame)(v : SU2),
      HasDerivAt (fun t : ℝ=>g k (flow a t*v)) (g (k+1) v*mark s a.1 q v) 0)
    (w : List Frame) (hw : w.length<4) (e : Frame) (v : SU2) :
    DifferentiableAt ℝ (fun t : ℝ=>outputWord w (g 0) (flow e t*v)) 0 := by
  have h0:=(hg 0 (by omega) e v).differentiableAt
  have h1:=(hg 1 (by omega) e v).differentiableAt
  have h2:=(hg 2 (by omega) e v).differentiableAt
  have h3:=(hg 3 (by omega) e v).differentiableAt
  have hm (u : SU2):=(hasDerivAt_mark_flow s u e q v).differentiableAt
  rcases w with _|⟨a,_|⟨b,_|⟨c,_|⟨d,w⟩⟩⟩⟩
  · exact h0
  · simp_rw [outputWord_one s q g hg]
    exact h1.mul (hm a.1)
  · simp_rw [outputWord_two s q g hg]
    exact ((h2.mul (hm a.1)).mul (hm b.1)).add (h1.mul (hm (a.1*b.1)))
  · simp_rw [outputWord_three s q g hg]
    have ht0 := ((h3.mul (hm a.1)).mul (hm b.1)).mul (hm c.1)
    have ht1 := (h2.mul (hm (a.1*b.1))).mul (hm c.1)
    have ht2 := (h2.mul (hm (a.1*c.1))).mul (hm b.1)
    have ht3 := (h2.mul (hm a.1)).mul (hm (b.1*c.1))
    have ht4 := h1.mul (hm (a.1*b.1*c.1))
    exact (((ht0.add ht1).add ht2).add ht3).add ht4
  · simp only [List.length_cons] at hw;omega

lemma badKernel_word_tail {s δ : ℝ} (hs : 1≤s) (hδ : 1≤s*δ) (q : ℍ) (hq : ‖q‖≤1)
    (w : List Frame) (hw : w.length≤4) :
    (∫v : SU2,|outputWord w (badKernel s δ q) v|)≤
      1088000000*(Real.sqrt s)^w.length*Real.exp (8-s*δ/2) := by
  have hs0 : 0<s:=by linarith only [hs]
  have hd0 : 0<δ:=(mul_pos_iff_of_pos_left hs0).mp (by linarith only [hδ])
  rw [←cutoffKernelJet_eq_badKernel hs0.ne' hd0.ne']
  exact cutoff_word_tail hs hδ q hq w hw

lemma continuous_badKernel_word {s δ : ℝ} (hs : s≠0) (hδ : δ≠0) (q : ℍ)
    (w : List Frame) (hw : w.length≤4) : Continuous (outputWord w (badKernel s δ q)) := by
  rw [←cutoffKernelJet_eq_badKernel hs hδ]
  exact continuous_outputWord s q (cutoffKernelJet s δ q)
    (hasDerivAt_cutoffKernelJet s δ q) (continuous_cutoffKernelJet s δ q) w hw

lemma differentiableAt_badKernel_word {s δ : ℝ} (hs : s≠0) (hδ : δ≠0) (q : ℍ)
    (w : List Frame) (hw : w.length<4) (a : Frame) (v : SU2) :
    DifferentiableAt ℝ (fun t : ℝ=>outputWord w (badKernel s δ q) (flow a t*v)) 0 := by
  rw [←cutoffKernelJet_eq_badKernel hs hδ]
  exact differentiableAt_outputWord s q (cutoffKernelJet s δ q)
    (hasDerivAt_cutoffKernelJet s δ q) w hw a v

/-- Uniform thermal cost for every order through four, including zero. -/
lemma badKernel_word_thermal {β₀ β p : ℝ}
    (hβ₀ : 1≤β₀) (hwindow : β₀/2≤β) (hβ : β≤β₀) (hp : 512≤p^2)
    (q : ℍ) (hq : ‖q‖≤1) (w : List Frame) (hw : w.length≤4) :
    (∫v : SU2,|outputWord w (badKernel (4*β₀) (p^2/(8*β)) q) v|)≤
      (Real.sqrt β)^w.length*Real.exp (-p^2/8) := by
  have hb : 0<β:=by linarith only [hβ₀,hwindow]
  have hs : 1≤4*β₀:=by linarith only [hβ₀]
  have hcost : p^2/2≤(4*β₀)*(p^2/(8*β)) := by
    rw [show (4*β₀)*(p^2/(8*β))=β₀*p^2/(2*β) by field_simp;ring]
    apply (le_div_iff₀ (by positivity : (0:ℝ)<2*β)).mpr
    have hm:=mul_le_mul_of_nonneg_right hβ (sq_nonneg p)
    nlinarith only [hm]
  have hd : 1≤(4*β₀)*(p^2/(8*β)):=by linarith only [hp,hcost]
  have hr : Real.sqrt (4*β₀)≤3*Real.sqrt β := by
    nlinarith only [Real.sq_sqrt (by linarith only [hβ₀] : 0≤4*β₀),
      Real.sq_sqrt hb.le,Real.sqrt_nonneg (4*β₀),Real.sqrt_nonneg β,hwindow,hb]
  have hpw : (Real.sqrt (4*β₀))^w.length≤81*(Real.sqrt β)^w.length := by
    apply (pow_le_pow_left₀ (Real.sqrt_nonneg _) hr _).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by
      have hh:=pow_le_pow_right₀ (by norm_num : (1:ℝ)≤3) hw
      norm_num at hh ⊢;exact hh) (by positivity)
  have hC : (88128000000:ℝ)≤Real.exp 56 := by
    have htwo : (2:ℝ)≤Real.exp 1:=by linarith only [Real.add_one_le_exp (1:ℝ)]
    calc
      _≤(2:ℝ)^56:=by norm_num
      _≤(Real.exp 1)^56:=pow_le_pow_left₀ (by norm_num) htwo 56
      _=Real.exp 56:=by rw [←Real.exp_nat_mul];norm_num
  have hsmall : 88128000000*Real.exp (8-(4*β₀)*(p^2/(8*β))/2)≤Real.exp (-p^2/8) := by
    calc
      _≤Real.exp 56*Real.exp (8-(4*β₀)*(p^2/(8*β))/2):=
        mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le
      _=Real.exp (64-(4*β₀)*(p^2/(8*β))/2):=by rw [←Real.exp_add];congr 1;ring
      _≤Real.exp (-p^2/8):=Real.exp_le_exp.mpr (by linarith only [hp,hcost])
  calc
    _≤1088000000*(Real.sqrt (4*β₀))^w.length*Real.exp (8-(4*β₀)*(p^2/(8*β))/2):=
      badKernel_word_tail hs hd q hq w hw
    _≤1088000000*(81*(Real.sqrt β)^w.length)*Real.exp (8-(4*β₀)*(p^2/(8*β))/2):=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpw (by norm_num)) (Real.exp_pos _).le
    _=(Real.sqrt β)^w.length*(88128000000*Real.exp (8-(4*β₀)*(p^2/(8*β))/2)):=by ring
    _≤_:=mul_le_mul_of_nonneg_left hsmall (by positivity)


open WilsonOrderedLie
lemma outputWord_append (u w : List Frame) (f : SU2→ℝ) :
    outputWord (u++w) f=outputWord w (outputWord u f) := by
  simp only [outputWord,List.foldl_append]

def atLink {ι : Type*} [DecidableEq ι] (w : List (ι×Frame)) (i : ι) : List Frame :=
  (w.filter (fun x=>x.1=i)).map Prod.snd

lemma atLink_length {ι : Type*} [DecidableEq ι] (w : List (ι×Frame)) (i : ι) :
    (atLink w i).length≤w.length := by
  simp only [atLink,List.length_map]
  exact List.length_filter_le _ _

@[simp] lemma atLink_append {ι : Type*} [DecidableEq ι] (u w : List (ι×Frame)) (i : ι) :
    atLink (u++w) i=atLink u i++atLink w i := by
  simp only [atLink,List.filter_append,List.map_append]

@[simp] lemma atLink_singleton {ι : Type*} [DecidableEq ι] (e i : ι) (a : Frame) :
    atLink [(e,a)] i=if e=i then [a] else [] := by
  by_cases h : e=i <;> simp [atLink,h]

lemma product_rotate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι→SU2→ℝ) (e : ι) (a : Frame) (t : ℝ) (V : ι→SU2) :
    (∏i,f i (rotateLink e a t V i))=
      (∏i∈univ.erase e,f i (V i))*f e (flow a t*V e) := by
  rw [←Finset.prod_erase_mul _ _ (mem_univ e)]
  apply congrArg₂ (·*·)
  · apply Finset.prod_congr rfl
    intro i hi
    simp only [rotateLink,ne_of_mem_erase hi,ite_false]
  · simp [rotateLink]

/-- Product responses keep the original order on each coordinate. -/
theorem realResponse_product {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι→SU2→ℝ)
    (hf : ∀i (w : List Frame),w.length<4→∀(a : Frame)(v : SU2),
      DifferentiableAt ℝ (fun t : ℝ=>outputWord w (f i) (flow a t*v)) 0)
    (w : List (ι×Frame)) (hw : w.length≤4) (V : ι→SU2) :
    realResponse (fun W=>∏i,f i (W i)) w V=
      ∏i,outputWord (atLink w i) (f i) (V i) := by
  induction w using List.reverseRecOn generalizing V with
  | nil => simp [realResponse,atLink,outputWord]
  | append_singleton w x ih =>
    rcases x with ⟨e,a⟩
    have hw0 : w.length<4:=by simp only [List.length_append,List.length_singleton] at hw;omega
    have he : realResponse (fun W=>∏i,f i (W i)) w=
        fun W=>∏i,outputWord (atLink w i) (f i) (W i) := by
      funext W
      exact ih (by omega) W
    rw [realResponse_append,he]
    change deriv (fun t : ℝ=> (∏i,outputWord (atLink w i) (f i) (rotateLink e a t V i))) 0=_
    simp_rw [product_rotate]
    rw [deriv_const_mul]
    · have he' : deriv (fun t : ℝ=>outputWord (atLink w e) (f e) (flow a t*V e)) 0=
          outputWord (atLink w e++[a]) (f e) (V e) := by
        rw [outputWord_append]
        rfl
      rw [he',←Finset.prod_erase_mul _ _ (mem_univ e)]
      apply congrArg₂ (·*·)
      · apply Finset.prod_congr rfl
        intro i hi
        simp only [atLink_append,atLink_singleton,Ne.symm (ne_of_mem_erase hi),ite_false,List.append_nil]
      · simp only [atLink_append,atLink_singleton,ite_true]
    · exact hf e (atLink w e) (lt_of_le_of_lt (atLink_length w e) hw0) a (V e)


@[simp] lemma atLink_cons {ι : Type*} [DecidableEq ι] (e i : ι) (a : Frame) (w : List (ι×Frame)) :
    atLink ((e,a)::w) i=if e=i then a::atLink w i else atLink w i := by
  by_cases h : e=i <;> simp [atLink,h]

lemma sum_atLink_length {ι : Type*} [Fintype ι] [DecidableEq ι] (w : List (ι×Frame)) :
    (∑i,(atLink w i).length)=w.length := by
  induction w with
  | nil => simp [atLink]
  | cons x w ih =>
    rcases x with ⟨e,a⟩
    have he (i : ι) : (atLink ((e,a)::w) i).length=(atLink w i).length+(if e=i then 1 else 0) := by
      by_cases h : e=i <;> simp [atLink_cons,h]
    simp only [he,sum_add_distrib,ih,Fintype.sum_ite_eq,List.length_cons]

lemma atLink_nil_outside {ι : Type*} [DecidableEq ι] (S : Finset ι) (w : List (ι×Frame))
    (hw : ∀x∈w,x.1∈S) (i : ι) (hi : i∉S) : atLink w i=[] := by
  unfold atLink
  suffices w.filter (fun x=>x.1=i)=[] by rw [this];rfl
  apply List.filter_eq_nil_iff.mpr
  intro x hx
  simp only [decide_eq_true_eq]
  intro he
  exact hi (he ▸ hw x hx)

section Product
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def patternFactor (s δ : ℝ) (Q : ι→ℍ) (S : Finset ι) (i : ι) : SU2→ℝ :=
  if i∈S then badKernel s δ (Q i) else rho s (Q i)

/-- The entire normalized product kernel remains outside the selected mismatch set. -/
def patternDensity (s δ : ℝ) (Q : ι→ℍ) (S : Finset ι) (V : ι→SU2) : ℝ :=
  ∏i,patternFactor s δ Q S i (V i)

omit [Fintype ι] in
lemma patternFactor_nonneg (s δ : ℝ) (Q : ι→ℍ) (S : Finset ι) (i : ι) (v : SU2) :
    0≤patternFactor s δ Q S i v := by
  by_cases hi : i∈S
  · simpa only [patternFactor,ite_eq_left hi,Function.comp_def] using badKernel_nonneg s δ (Q i) v
  · simpa only [patternFactor,ite_eq_right hi,Function.comp_def] using (rho_pos s (Q i) v).le

lemma patternDensity_bounds (s δ : ℝ) (Q : ι→ℍ) (S : Finset ι) (V : ι→SU2) :
    0≤patternDensity s δ Q S V ∧ patternDensity s δ Q S V≤∏i,rho s (Q i) (V i) := by
  constructor
  · exact Finset.prod_nonneg (fun i _=>patternFactor_nonneg s δ Q S i (V i))
  · apply Finset.prod_le_prod₀ (fun i _=>patternFactor_nonneg s δ Q S i (V i))
    intro i _
    by_cases hi : i∈S
    · simpa only [patternFactor,ite_eq_left hi,Function.comp_def] using badKernel_le_rho s δ (Q i) (V i)
    · simp [patternFactor,hi]

omit [Fintype ι] in
lemma differentiableAt_patternFactor {s δ : ℝ} (hs : s≠0) (hδ : δ≠0)
    (Q : ι→ℍ) (S : Finset ι) (i : ι) (w : List Frame) (hw : w.length<4)
    (a : Frame) (v : SU2) :
    DifferentiableAt ℝ (fun t : ℝ=>outputWord w (patternFactor s δ Q S i) (flow a t*v)) 0 := by
  by_cases hi : i∈S
  · simpa only [patternFactor,ite_eq_left hi,Function.comp_def] using differentiableAt_badKernel_word hs hδ (Q i) w hw a v
  · simp only [patternFactor,ite_eq_right hi]
    exact differentiableAt_outputWord s (Q i) (fun _=>rho s (Q i))
      (fun _ _ b z=>hasDerivAt_rho_flow s b (Q i) z) w hw a v

lemma patternDensity_response {s δ : ℝ} (hs : s≠0) (hδ : δ≠0)
    (Q : ι→ℍ) (S : Finset ι) (w : List (ι×Frame)) (hw : w.length≤4) (V : ι→SU2) :
    realResponse (patternDensity s δ Q S) w V=
      ∏i,outputWord (atLink w i) (patternFactor s δ Q S i) (V i) :=
  realResponse_product _ (differentiableAt_patternFactor hs hδ Q S) w hw V

/-- All mixed placements of at most four true output derivatives are covered. -/
theorem patternDensity_thermal_L1 {β₀ β p : ℝ}
    (hβ₀ : 1≤β₀) (hwindow : β₀/2≤β) (hβ : β≤β₀) (hp : 512≤p^2)
    (Q : ι→ℍ) (hQ : ∀i,‖Q i‖≤1) (S : Finset ι)
    (w : List (ι×Frame)) (hw : w.length≤4) (hws : ∀x∈w,x.1∈S) :
    (∫V : ι→SU2,|realResponse (patternDensity (4*β₀) (p^2/(8*β)) Q S) w V|)≤
      (Real.sqrt β)^w.length*Real.exp (-p^2/8*(S.card:ℝ)) := by
  have hb : 0<β:=by linarith only [hβ₀,hwindow]
  have hs0 : (4*β₀)≠0:=by linarith only [hβ₀]
  have hd0 : p^2/(8*β)≠0:=ne_of_gt (div_pos (by linarith only [hp]) (by positivity))
  simp_rw [patternDensity_response hs0 hd0 Q S w hw,Finset.abs_prod]
  rw [volume_pi,integral_fintype_prod_eq_prod (μ:=fun _ : ι=>(volume : Measure SU2))
    (f:=fun i v=>|outputWord (atLink w i) (patternFactor (4*β₀) (p^2/(8*β)) Q S i) v|)]
  have hi (i : ι) :
      (∫v : SU2,|outputWord (atLink w i) (patternFactor (4*β₀) (p^2/(8*β)) Q S i) v|)≤
        (Real.sqrt β)^(atLink w i).length*(if i∈S then Real.exp (-p^2/8) else 1) := by
    by_cases hS : i∈S
    · simpa only [patternFactor,ite_eq_left hS] using
        badKernel_word_thermal hβ₀ hwindow hβ hp (Q i) (hQ i) (atLink w i)
          ((atLink_length w i).trans hw)
    · rw [atLink_nil_outside S w hws i hS]
      simp only [patternFactor,ite_eq_right hS,outputWord,List.foldl_nil,List.length_nil,pow_zero,
        one_mul,abs_of_pos (rho_pos _ _ _),integral_rho,le_refl]
  calc
    _≤∏i,(Real.sqrt β)^(atLink w i).length*(if i∈S then Real.exp (-p^2/8) else 1):=
      Finset.prod_le_prod₀ (fun i _=>integral_nonneg (fun _=>abs_nonneg _)) (fun i _=>hi i)
    _=(Real.sqrt β)^w.length*Real.exp (-p^2/8*(S.card:ℝ)):=by
      rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,sum_atLink_length,Fintype.prod_ite_mem]
      simp only [Finset.prod_const]
      rw [←Real.exp_nat_mul]
      congr 2;ring

end Product


lemma rho_word_L1 {s : ℝ} (hs : 1≤s) (q : ℍ) (hq : ‖q‖≤1)
    (w : List Frame) (hw : w.length≤4) :
    (∫v : SU2,|outputWord w (rho s q) v|)≤17*(Real.sqrt s)^w.length := by
  have hs0 : 0<s:=by linarith only [hs]
  have hsq:=Real.sq_sqrt hs0.le
  rcases w with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,w⟩⟩⟩⟩⟩
  · simp only [outputWord,List.foldl_nil,List.length_nil,pow_zero,mul_one,
      abs_of_pos (rho_pos s q _),integral_rho];norm_num
  · have hh:=response1_l1 hs0 q hq a
    simp only [List.length_cons,List.length_nil,Nat.zero_add,pow_one]
    change (∫v : SU2,|response1 s q a v|)≤17*Real.sqrt s
    exact hh.trans (by nlinarith only [Real.sqrt_nonneg s])
  · have hh:=response2_l1 hs0.le q hq a b
    change (∫v : SU2,|response2 s q a b v|)≤17*(Real.sqrt s)^2
    rw [hsq];linarith only [hh,hs0]
  · have hh:=response3_l1 hs q hq a b c
    change (∫v : SU2,|response3 s q a b c v|)≤17*(Real.sqrt s)^3
    rw [show (Real.sqrt s)^3=s*Real.sqrt s by rw [pow_succ,hsq]]
    nlinarith only [hh,mul_nonneg hs0.le (Real.sqrt_nonneg s)]
  · have hh:=response4_l1 hs q hq a b c d
    change (∫v : SU2,|response4 s q a b c d v|)≤17*(Real.sqrt s)^4
    rw [show (Real.sqrt s)^4=s^2 by rw [show (4:ℕ)=2*2 by omega,pow_mul,hsq]]
    exact hh
  · simp only [List.length_cons] at hw;omega

lemma rho_word_thermal {β₀ β : ℝ} (hβ₀ : 1≤β₀) (hwindow : β₀/2≤β)
    (q : ℍ) (hq : ‖q‖≤1) (w : List Frame) (hw : w.length≤4) :
    (∫v : SU2,|outputWord w (rho (4*β₀) q) v|)≤
      (64:ℝ)^w.length*(Real.sqrt β)^w.length := by
  have hb : 0<β:=by linarith only [hβ₀,hwindow]
  by_cases hz : w=[]
  · subst w;simp only [outputWord,List.foldl_nil,List.length_nil,pow_zero,mul_one,
      abs_of_pos (rho_pos _ _ _),integral_rho,le_refl]
  have hlen : 1≤w.length:=by have hh:=List.length_pos_iff.mpr hz;omega
  have hr : Real.sqrt (4*β₀)≤3*Real.sqrt β:=by
    nlinarith only [Real.sq_sqrt (by linarith only [hβ₀] : 0≤4*β₀),Real.sq_sqrt hb.le,
      Real.sqrt_nonneg (4*β₀),Real.sqrt_nonneg β,hwindow,hb]
  have hC : (17:ℝ)*3^w.length≤64^w.length := by
    have hh : w.length=1 ∨ w.length=2 ∨ w.length=3 ∨ w.length=4:=by omega
    rcases hh with hh|hh|hh|hh <;> rw [hh] <;> norm_num
  calc
    _≤17*(Real.sqrt (4*β₀))^w.length:=rho_word_L1 (by linarith only [hβ₀]) q hq w hw
    _≤17*(3*Real.sqrt β)^w.length:=mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) hr _) (by norm_num)
    _=(17*3^w.length)*(Real.sqrt β)^w.length:=by rw [mul_pow];ring
    _≤_:=mul_le_mul_of_nonneg_right hC (by positivity)


section AllPlacements
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma patternDensity_thermal_L1_all {β₀ β p : ℝ}
    (hβ₀ : 1≤β₀) (hwindow : β₀/2≤β) (hβ : β≤β₀) (hp : 512≤p^2)
    (Q : ι→ℍ) (hQ : ∀i,‖Q i‖≤1) (S : Finset ι)
    (w : List (ι×Frame)) (hw : w.length≤4) :
    (∫V : ι→SU2,|realResponse (patternDensity (4*β₀) (p^2/(8*β)) Q S) w V|)≤
      (64:ℝ)^w.length*(Real.sqrt β)^w.length*Real.exp (-p^2/8*(S.card:ℝ)) := by
  have hb : 0<β:=by linarith only [hβ₀,hwindow]
  have hs0 : (4*β₀)≠0:=by linarith only [hβ₀]
  have hd0 : p^2/(8*β)≠0:=ne_of_gt (div_pos (by linarith only [hp]) (by positivity))
  simp_rw [patternDensity_response hs0 hd0 Q S w hw,Finset.abs_prod]
  rw [volume_pi,integral_fintype_prod_eq_prod (μ:=fun _ : ι=>(volume : Measure SU2))
    (f:=fun i v=>|outputWord (atLink w i) (patternFactor (4*β₀) (p^2/(8*β)) Q S i) v|)]
  have hi (i : ι) :
      (∫v : SU2,|outputWord (atLink w i) (patternFactor (4*β₀) (p^2/(8*β)) Q S i) v|)≤
        ((64:ℝ)*Real.sqrt β)^(atLink w i).length*(if i∈S then Real.exp (-p^2/8) else 1) := by
    by_cases hS : i∈S
    · simp only [patternFactor,ite_eq_left hS]
      apply (badKernel_word_thermal hβ₀ hwindow hβ hp (Q i) (hQ i) (atLink w i)
        ((atLink_length w i).trans hw)).trans
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by nlinarith only [Real.sqrt_nonneg β]) _
    · simpa only [patternFactor,ite_eq_right hS,mul_one,mul_pow] using
        rho_word_thermal hβ₀ hwindow (Q i) (hQ i) (atLink w i) ((atLink_length w i).trans hw)
  calc
    _≤∏i,((64:ℝ)*Real.sqrt β)^(atLink w i).length*(if i∈S then Real.exp (-p^2/8) else 1):=
      Finset.prod_le_prod₀ (fun i _=>integral_nonneg (fun _=>abs_nonneg _)) (fun i _=>hi i)
    _=(64:ℝ)^w.length*(Real.sqrt β)^w.length*Real.exp (-p^2/8*(S.card:ℝ)):=by
      rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,sum_atLink_length,Fintype.prod_ite_mem]
      simp only [Finset.prod_const]
      rw [←Real.exp_nat_mul,mul_pow]
      congr 2;ring

/-- A nonempty bad pattern pays all placements of at most four output derivatives. -/
theorem patternDensity_thermal_small {β₀ β p : ℝ}
    (hβ₀ : 1≤β₀) (hwindow : β₀/2≤β) (hβ : β≤β₀) (hp : 512≤p^2)
    (Q : ι→ℍ) (hQ : ∀i,‖Q i‖≤1) (S : Finset ι) (hS : S.Nonempty)
    (w : List (ι×Frame)) (hw : w.length≤4) :
    (∫V : ι→SU2,|realResponse (patternDensity (4*β₀) (p^2/(8*β)) Q S) w V|)≤
      (Real.sqrt β)^w.length*Real.exp (-p^2/16*(S.card:ℝ)) := by
  have hn : (1:ℝ)≤(S.card:ℝ):=by exact_mod_cast Finset.one_le_card.mpr hS
  have hm:=mul_le_mul_of_nonneg_left hn (sq_nonneg p)
  have hC : (64:ℝ)^w.length≤Real.exp 24 := by
    have htwo : (2:ℝ)≤Real.exp 1:=by linarith only [Real.add_one_le_exp (1:ℝ)]
    calc
      _≤(64:ℝ)^4:=pow_le_pow_right₀ (by norm_num) hw
      _=(2:ℝ)^24:=by norm_num
      _≤(Real.exp 1)^24:=pow_le_pow_left₀ (by norm_num) htwo 24
      _=Real.exp 24:=by rw [←Real.exp_nat_mul];norm_num
  have hh : (64:ℝ)^w.length*Real.exp (-p^2/8*(S.card:ℝ))≤Real.exp (-p^2/16*(S.card:ℝ)) := by
    calc
      _≤Real.exp 24*Real.exp (-p^2/8*(S.card:ℝ)):=mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le
      _=Real.exp (24-p^2/8*(S.card:ℝ)):=by rw [←Real.exp_add];congr 1;ring
      _≤_:=Real.exp_le_exp.mpr (by nlinarith only [hp,hm])
  have he:=patternDensity_thermal_L1_all hβ₀ hwindow hβ hp Q hQ S w hw
  calc
    _≤(64:ℝ)^w.length*(Real.sqrt β)^w.length*Real.exp (-p^2/8*(S.card:ℝ)):=he
    _=(Real.sqrt β)^w.length*((64:ℝ)^w.length*Real.exp (-p^2/8*(S.card:ℝ))):=by ring
    _≤_:=mul_le_mul_of_nonneg_left hh (by positivity)

lemma patternDensity_eq_product (s δ : ℝ) (Q : ι→ℍ) (S : Finset ι) (V : ι→SU2) :
    patternDensity s δ Q S V=(∏i,rho s (Q i) (V i))*
      ∏i∈S,(1-Mettapedia.Analysis.PolynomialCutoff.cutoff ((‖Q i‖-pairing (V i) (Q i))/δ-1)) := by
  have he (i : ι) : patternFactor s δ Q S i (V i)=rho s (Q i) (V i)*
      (if i∈S then 1-Mettapedia.Analysis.PolynomialCutoff.cutoff ((‖Q i‖-pairing (V i) (Q i))/δ-1) else 1) := by
    by_cases h : i∈S <;> simp [patternFactor,badKernel,h]
  simp only [patternDensity,he,Finset.prod_mul_distrib,Fintype.prod_ite_mem]

end AllPlacements

lemma continuous_badKernel_word_joint {s δ : ℝ} (hs : s≠0) (hδ : δ≠0)
    (w : List Frame) (hw : w.length≤4) :
    Continuous (fun z : ℍ×SU2=>outputWord w (badKernel s δ z.1) z.2) := by
  simp_rw [←cutoffKernelJet_eq_badKernel hs hδ]
  have h0:=continuous_cutoffKernelJet_joint s δ 0 (by omega)
  have h1:=continuous_cutoffKernelJet_joint s δ 1 (by omega)
  have h2:=continuous_cutoffKernelJet_joint s δ 2 (by omega)
  have h3:=continuous_cutoffKernelJet_joint s δ 3 (by omega)
  have hm (u : SU2) : Continuous (fun z : ℍ×SU2=>mark s u z.1 z.2) := by unfold mark pairing;fun_prop
  rcases w with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,w⟩⟩⟩⟩⟩
  · exact h0
  · simp_rw [outputWord_one s _ (cutoffKernelJet s δ _) (hasDerivAt_cutoffKernelJet s δ _)];fun_prop
  · simp_rw [outputWord_two s _ (cutoffKernelJet s δ _) (hasDerivAt_cutoffKernelJet s δ _)];fun_prop
  · simp_rw [outputWord_three s _ (cutoffKernelJet s δ _) (hasDerivAt_cutoffKernelJet s δ _)];fun_prop
  · exact continuous_cutoff_response4_joint s δ a b c d
  · simp only [List.length_cons] at hw;omega

lemma continuous_rho_word_joint (s : ℝ) (w : List Frame) (hw : w.length≤4) :
    Continuous (fun z : ℍ×SU2=>outputWord w (rho s z.1) z.2) := by
  rcases w with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,w⟩⟩⟩⟩⟩
  · have hc : Continuous (fun z : ℍ × SU2 => ((s, z.1), z.2)) :=
      (continuous_const.prodMk continuous_fst).prodMk continuous_snd
    have h := continuous_rho.comp hc
    exact h
  · exact continuous_response1 s a
  · exact continuous_response2 s a b
  · exact continuous_response3 s a b c
  · exact continuous_response4 s a b c d
  · simp only [List.length_cons] at hw;omega

section CurrentLaw
variable {X ι : Type*} [Fintype ι] [DecidableEq ι]
  [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
lemma continuous_pattern_response {s δ : ℝ} (hs : s≠0) (hδ : δ≠0) (Q : ι→C(X,ℍ))
    (S : Finset ι) (w : List (ι×Frame)) (hw : w.length≤4) :
    Continuous (fun z : X×(ι→SU2)=>realResponse (patternDensity s δ (fun i=>Q i z.1) S) w z.2) := by
  simp_rw [patternDensity_response hs hδ _ S w hw]
  apply continuous_finsetProd
  intro i _
  have hc : Continuous (fun z : X×(ι→SU2)=>(Q i z.1,z.2 i)):=
    ((Q i).continuous.comp continuous_fst).prodMk ((continuous_apply i).comp continuous_snd)
  by_cases hi : i∈S
  · simpa only [patternFactor,ite_eq_left hi,Function.comp_def] using
      (continuous_badKernel_word_joint hs hδ (atLink w i) ((atLink_length w i).trans hw)).comp hc
  · simpa only [patternFactor,ite_eq_right hi,Function.comp_def] using
      (continuous_rho_word_joint s (atLink w i) ((atLink_length w i).trans hw)).comp hc

omit [SecondCountableTopology X] in
lemma integrable_pattern_response (μ : Measure X) [IsFiniteMeasure μ]
    {s δ : ℝ} (hs : s≠0) (hδ : δ≠0) (Q : ι→C(X,ℍ)) (A : C(X,ℝ))
    (S : Finset ι) (w : List (ι×Frame)) (hw : w.length≤4) :
    Integrable (fun z : X×(ι→SU2)=>A z.1*realResponse (patternDensity s δ (fun i=>Q i z.1) S) w z.2)
      (μ.prod volume) := by
  have hc:=((A.continuous.comp continuous_fst).mul (continuous_pattern_response hs hδ Q S w hw))
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [SecondCountableTopology X] in
/-- No independence or convexity is imposed on the current input law. -/
theorem prior_pattern_thermal_small (μ : Measure X) [IsFiniteMeasure μ]
    {β₀ β p : ℝ} (hβ₀ : 1≤β₀) (hwindow : β₀/2≤β) (hβ : β≤β₀) (hp : 512≤p^2)
    (Q : ι→C(X,ℍ)) (hQ : ∀i x,‖Q i x‖≤1) (A : C(X,ℝ))
    (S : Finset ι) (hS : S.Nonempty) (w : List (ι×Frame)) (hw : w.length≤4) :
    (∫x,(∫V : ι→SU2,|A x| *|realResponse (patternDensity (4*β₀) (p^2/(8*β)) (fun i=>Q i x) S) w V|) ∂μ)≤
      ((Real.sqrt β)^w.length*Real.exp (-p^2/16*(S.card:ℝ)))*(∫x,|A x| ∂μ) := by
  simp_rw [integral_const_mul]
  calc
    _≤∫x,|A x| *((Real.sqrt β)^w.length*Real.exp (-p^2/16*(S.card:ℝ))) ∂μ:=by
      apply integral_mono_of_nonneg
      · exact ae_of_all _ (fun x=>mul_nonneg (abs_nonneg _) (integral_nonneg (fun _=>abs_nonneg _)))
      · exact (A.continuous.abs.mul continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      · exact ae_of_all _ (fun x=>mul_le_mul_of_nonneg_left
          (patternDensity_thermal_small hβ₀ hwindow hβ hp (fun i=>Q i x) (fun i=>hQ i x) S hS w hw) (abs_nonneg _))
    _=_:=by rw [integral_mul_const];ring

end CurrentLaw


lemma hasDerivAt_pattern_response {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s δ : ℝ} (hs : s≠0) (hδ : δ≠0) (Q : ι→ℍ) (S : Finset ι)
    (w : List (ι×Frame)) (hw : w.length<4) (e : ι) (a : Frame) (V : ι→SU2) :
    HasDerivAt (fun t : ℝ=>realResponse (patternDensity s δ Q S) w (rotateLink e a t V))
      (realResponse (patternDensity s δ Q S) (w++[(e,a)]) V) 0 := by
  have hd : DifferentiableAt ℝ
      (fun t : ℝ=>realResponse (patternDensity s δ Q S) w (rotateLink e a t V)) 0 := by
    simp_rw [patternDensity_response hs hδ Q S w (by omega),product_rotate]
    exact (differentiableAt_patternFactor hs hδ Q S e (atLink w e)
      (lt_of_le_of_lt (atLink_length w e) hw) a (V e)).const_mul _
  rw [realResponse_append]
  exact hd.hasDerivAt

section Mixture
variable {X ι : Type*} [Fintype ι] [DecidableEq ι]
  [TopologicalSpace X] [CompactSpace X] [Nonempty X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  (μ : Measure X) [IsFiniteMeasure μ]

omit [SecondCountableTopology X] in
/-- True ordered derivatives commute with the actual signed mixture. -/
theorem mixture_pattern_response {s δ : ℝ} (hs : s≠0) (hδ : δ≠0)
    (Q : ι→C(X,ℍ)) (A : C(X,ℝ)) (S : Finset ι)
    (w : List (ι×Frame)) (hw : w.length≤4) (V : ι→SU2) :
    realResponse (fun W=>∫x,A x*patternDensity s δ (fun i=>Q i x) S W ∂μ) w V=
      ∫x,A x*realResponse (patternDensity s δ (fun i=>Q i x) S) w V ∂μ := by
  induction w using List.reverseRecOn generalizing V with
  | nil => rfl
  | append_singleton w x ih =>
    rcases x with ⟨e,a⟩
    have hw0 : w.length<4:=by simp only [List.length_append,List.length_singleton] at hw;omega
    have he : realResponse (fun W=>∫x,A x*patternDensity s δ (fun i=>Q i x) S W ∂μ) w=
        fun W=>∫x,A x*realResponse (patternDensity s δ (fun i=>Q i x) S) w W ∂μ := by
      funext W;exact ih (by omega) W
    rw [realResponse_append,he]
    let f (t : ℝ) (x : X):=A x*realResponse (patternDensity s δ (fun i=>Q i x) S) w (rotateLink e a t V)
    let rate (t : ℝ) (x : X):=A x*realResponse (patternDensity s δ (fun i=>Q i x) S)
      (w++[(e,a)]) (rotateLink e a t V)
    have hrot : Continuous (fun z : ℝ×X=>(z.2,rotateLink e a z.1 V)) := by
      apply continuous_snd.prodMk
      apply continuous_pi
      intro i
      by_cases hi : i=e
      · subst i
        simp only [rotateLink,ite_true]
        exact ((continuous_flow a).comp continuous_fst).mul continuous_const
      · simp only [rotateLink,hi,ite_false]
        exact continuous_const
    have hA : Continuous (fun z : ℝ×X=>A z.2):=A.continuous.comp continuous_snd
    have hF := (continuous_pattern_response hs hδ Q S w (by omega)).comp hrot
    have hR := (continuous_pattern_response hs hδ Q S (w++[(e,a)]) hw).comp hrot
    have hf : Continuous f.uncurry:=by
      simpa only [Function.comp_def,Function.uncurry_def,Pi.mul_def,f] using hA.mul hF
    have hr : Continuous rate.uncurry:=by
      simpa only [Function.comp_def,Function.uncurry_def,Pi.mul_def,rate] using hA.mul hR
    have hd (t : ℝ) (x : X) : HasDerivAt (fun r=>f r x) (rate t x) t:=
      (derivative_at_rotateLink e a _ _
        (hasDerivAt_pattern_response hs hδ (fun i=>Q i x) S w hw0 e a) V t).const_mul (A x)
    have hh:=Mettapedia.Analysis.CompactMeanContinuousRate.hasDerivAt_integral_of_continuous μ f rate hf hr hd 0
    simpa only [realResponse,f,rate,rotateLink_zero] using hh.deriv

/-- The generated mismatch subdensity itself has the thermal mixed-response bound. -/
theorem mixture_pattern_thermal_small {β₀ β p : ℝ}
    (hβ₀ : 1≤β₀) (hwindow : β₀/2≤β) (hβ : β≤β₀) (hp : 512≤p^2)
    (Q : ι→C(X,ℍ)) (hQ : ∀i x,‖Q i x‖≤1) (A : C(X,ℝ))
    (S : Finset ι) (hS : S.Nonempty) (w : List (ι×Frame)) (hw : w.length≤4) :
    (∫V : ι→SU2,|realResponse
      (fun W=>∫x,A x*patternDensity (4*β₀) (p^2/(8*β)) (fun i=>Q i x) S W ∂μ) w V|)≤
      ((Real.sqrt β)^w.length*Real.exp (-p^2/16*(S.card:ℝ)))*(∫x,|A x| ∂μ) := by
  have hb : 0<β:=by linarith only [hβ₀,hwindow]
  have hs0 : (4*β₀)≠0:=by linarith only [hβ₀]
  have hd0 : p^2/(8*β)≠0:=ne_of_gt (div_pos (by linarith only [hp]) (by positivity))
  simp_rw [mixture_pattern_response μ hs0 hd0 Q A S w hw]
  have hcA : Continuous (fun z : (ι→SU2)×X=>A z.2):=A.continuous.comp continuous_snd
  have hcR := (continuous_pattern_response hs0 hd0 Q S w hw).comp
    (continuous_swap : Continuous (fun z : (ι→SU2)×X=>(z.2,z.1)))
  have hc : Continuous (fun z : (ι→SU2)×X=>A z.2*
      realResponse (patternDensity (4*β₀) (p^2/(8*β)) (fun i=>Q i z.2) S) w z.1) := by
    simpa only [Function.comp_def,Pi.mul_def,Prod.swap] using hcA.mul hcR
  have hci : Integrable (fun z : (ι→SU2)×X=>|A z.2*
      realResponse (patternDensity (4*β₀) (p^2/(8*β)) (fun i=>Q i z.2) S) w z.1|) (volume.prod μ) :=
    hc.abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    _≤∫V : ι→SU2,∫x,|A x*realResponse (patternDensity (4*β₀) (p^2/(8*β)) (fun i=>Q i x) S) w V| ∂μ:=by
      apply integral_mono_of_nonneg
      · exact ae_of_all _ (fun _=>abs_nonneg _)
      · exact hci.integral_prod_left
      · apply ae_of_all
        intro V
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (f:=fun x=>A x*realResponse (patternDensity (4*β₀) (p^2/(8*β)) (fun i=>Q i x) S) w V) (μ:=μ)
    _=∫x,(∫V : ι→SU2,|A x*realResponse (patternDensity (4*β₀) (p^2/(8*β)) (fun i=>Q i x) S) w V|) ∂μ:=
      integral_integral_swap hci
    _≤_:=by
      simp_rw [abs_mul]
      exact prior_pattern_thermal_small μ hβ₀ hwindow hβ hp Q hQ A S hS w hw

end Mixture

open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonAveragedBlock SU2WilsonAveragedPaths

/-- The mismatch pattern is a subdensity of the actual implementing lattice kernel. -/
lemma actual_pattern_density (n : ℕ) (s δ : ℝ) (U : Field (doubleIndex n))
    (S : Finset (Link 4 n)) (V : Field n) :
    patternDensity s δ (mean U) S V=density n s (V,U)*
      ∏i∈S,(1-Mettapedia.Analysis.PolynomialCutoff.cutoff ((‖mean U i‖-pairing (V i) (mean U i))/δ-1)) :=
  patternDensity_eq_product s δ (mean U) S V

lemma actual_pattern_gauge (n : ℕ) (s δ : ℝ) (g : Site 4 (doubleIndex n)→SU2)
    (U : Field (doubleIndex n)) (S : Finset (Link 4 n)) (V : Field n) :
    patternDensity s δ (mean (WilsonDyadicGeometry.gaugeAct g U)) S
      (WilsonDyadicGeometry.gaugeAct (fun x=>g (doubleSite x)) V)=patternDensity s δ (mean U) S V := by
  apply Finset.prod_congr rfl
  intro l _
  by_cases hl : l∈S
  · simp only [patternFactor,hl,ite_true]
    change badKernel s δ (mean (WilsonDyadicGeometry.gaugeAct g U) l)
      (g (doubleSite l.1)*V l*(g (doubleSite (l.1+step l.2)))⁻¹)=_
    rw [mean_gauge]
    exact badKernel_frame s δ _ _ _ _
  · simp only [patternFactor,hl,ite_false]
    change rho s (mean (WilsonDyadicGeometry.gaugeAct g U) l)
      (g (doubleSite l.1)*V l*(g (doubleSite (l.1+step l.2)))⁻¹)=_
    rw [mean_gauge]
    exact rho_frame s _ _ _ _

/-- Constants precede volume, current probability law and arbitrary derivative locations. -/
theorem actual_prior_pattern_thermal_small {β₀ β p : ℝ}
    (hβ₀ : 1≤β₀) (hwindow : β₀/2≤β) (hβ : β≤β₀) (hp : 512≤p^2) (n : ℕ)
    (μ : Measure (Field (doubleIndex n))) [IsProbabilityMeasure μ]
    (S : Finset (Link 4 n)) (hS : S.Nonempty) (w : List (Link 4 n×Frame)) (hw : w.length≤4) :
    (∫V : Field n,|realResponse (fun W=>∫U,patternDensity (4*β₀) (p^2/(8*β)) (mean U) S W ∂μ) w V|)≤
      (Real.sqrt β)^w.length*Real.exp (-p^2/16*(S.card:ℝ)) := by
  have hh:=mixture_pattern_thermal_small μ hβ₀ hwindow hβ hp
    (fun i=>⟨fun U=>mean U i,continuous_mean i⟩) (fun i U=>norm_mean_le U i) 1 S hS w hw
  simpa only [ContinuousMap.one_apply,one_mul,abs_one,integral_const,probReal_univ,smul_eq_mul,mul_one,
    ContinuousMap.coe_mk] using hh

end Mettapedia.QuantumTheory.YangMills.WilsonKernelPatternResponse
