import Mettapedia.QuantumTheory.YangMills.WilsonKernelOutputResponse
import Mettapedia.QuantumTheory.YangMills.WilsonAveragedSmallLarge
import Mettapedia.Analysis.PolynomialCutoff

/-!
# Fourth output responses on kernel mismatch regions

Let h(q,v) = norm(q) - pairing(v,q). An exact half-temperature tilt of the
normalized SU(2) kernel and its Haar score moments give

  integral exp(s*h/2) * abs(D4 rho_s) <= 34 * s^2 * exp(8).

All four rotations act on the same output variable, in their stated order.
The centre may vanish. For s >= 1, s*delta >= 1 and norm(q) <= 1, define the
actual bad subdensity rho_s * (1 - cutoff(h/delta - 1)). It is zero for
h <= delta and equals rho_s for h >= 2*delta. Its true ordered fourth
response, including every cutoff contact, has Haar L1 norm at most

  1088000000 * s^2 * exp(8 - s*delta/2).

For s = 4*beta_start, beta_start >= 1, beta_start/2 <= beta <= beta_start,
p^2 >= 2 and delta = p^2/(8*beta), integration against any current input
probability law gives 69632000000 * beta^2 * exp(8 - p^2/4), uniformly
before the volume and the current law. For p^2 >= 512 the beta-normalized fourth
response is at most exp(-p^2/8). Finite signed input measures retain
their actual L1 mass. The cutoff is endpoint-gauge covariant; joint
continuity and integrability are proved, including at zero mean.

This pays a one-link mismatch component. It does not bound responses on
several output links, the low-mean branch, connected-region interfaces or
regular-boundary suprema. No restriction is divided by its bad mass.
Current source partition ratios and the signed curvature reserve remain
separate obligations.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open MeasureTheory Finset
open scoped Quaternion InnerProductSpace Topology
namespace Mettapedia.QuantumTheory.YangMills.WilsonKernelBirthResponse
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedKernel
open SU2WilsonAveragedFiniteEnergy WilsonKernelOutputResponse

private lemma ci {f : SU2 → ℝ} (hf : Continuous f) : Integrable f volume :=
  CompactTransferGap.IntegralKernel.integrable_continuous_fun _ hf

def tiltRatio (s : ℝ) (q : ℍ) : ℝ := Real.exp (s*‖q‖/2)*Z (s/2) q/Z s q

lemma tiltRatio_pos (s : ℝ) (q : ℍ) : 0<tiltRatio s q :=
  div_pos (mul_pos (Real.exp_pos _) (Z_pos _ _)) (Z_pos _ _)

lemma tilted_rho (s : ℝ) (q : ℍ) (v : SU2) :
    Real.exp (s*(‖q‖-pairing v q)/2)*rho s q v=tiltRatio s q*rho (s/2) q v := by
  simp only [rho,weight,ContinuousMap.coe_mk,tiltRatio]
  rw [←mul_div_assoc,←Real.exp_add]
  have he : s*(‖q‖-pairing v q)/2+s*pairing v q=s*‖q‖/2+(s/2)*pairing v q := by ring
  rw [he,Real.exp_add]
  field_simp [(Z_pos s q).ne',(Z_pos (s/2) q).ne']

lemma tiltRatio_le {s : ℝ} (hs : 0≤s) (q : ℍ) : tiltRatio s q≤Real.exp 8 := by
  have h:=kernel_mismatch_exp_moment_le (t:=(1/2:ℝ)) hs (by norm_num) (by norm_num) q
  have he (v : SU2) : (1/2:ℝ)*s*(‖q‖-pairing v q)=s*(‖q‖-pairing v q)/2 := by ring
  simp_rw [he,tilted_rho] at h
  simpa only [integral_const_mul,integral_rho,mul_one,show (16:ℝ)*(1/2)=8 by norm_num] using h

lemma half_evenMoment {s : ℝ} (hs : 0≤s) (q : ℍ) (hq : ‖q‖≤1) (a : Frame) (k : ℕ) :
    (∫v : SU2,score s a q v^(2*k)*rho (s/2) q v)≤
      (2:ℝ)^k*momentBudget k*s^k := by
  have he (v : SU2) : score s a q v=2*score (s/2) a q v := by unfold score;ring
  simp_rw [he,mul_pow,mul_assoc]
  rw [integral_const_mul]
  have h:=mul_le_mul_of_nonneg_left (evenMoment_unit (s:=s/2) (by positivity) a q hq k)
    (show 0≤(2:ℝ)^(2*k) by positivity)
  apply h.trans_eq
  rw [show 2*k=k+k by omega,pow_add,div_pow]
  field_simp

private lemma abs_pair (x y : ℝ) : |x*y|≤(x^2+y^2)/2 := by
  rw [abs_mul]
  nlinarith only [sq_nonneg (|x|-|y|),sq_abs x,sq_abs y]

private lemma abs_four (x y z w : ℝ) : |x*y*z*w|≤(x^4+y^4+z^4+w^4)/4 := by
  have h:=abs_pair (x*y) (z*w)
  rw [show x*y*z*w=(x*y)*(z*w) by ring]
  nlinarith only [h,sq_nonneg (x^2-y^2),sq_nonneg (z^2-w^2)]

private lemma contact_pair {s : ℝ} (hs : 0≤s) {c x y : ℝ} (hc : |c|≤s) :
    |c*x*y|≤(s/2)*(x^2+y^2) := by
  rw [mul_assoc,abs_mul]
  exact (mul_le_mul hc (abs_pair x y) (abs_nonneg _) hs).trans_eq (by ring)

private lemma contact_single {s : ℝ} (hs : 0≤s) {c x : ℝ} (hc : |c|≤s) :
    |c*x|≤(s/2)*(x^2+1) := by
  simpa using contact_pair hs (x:=x) (y:=1) hc

private lemma contact_two {s : ℝ} (hs : 0≤s) {c d : ℝ} (hc : |c|≤s) (hd : |d|≤s) :
    |c*d|≤s^2 := by
  rw [abs_mul,pow_two]
  exact mul_le_mul hc hd (abs_nonneg _) hs

def responseEnvelope (s : ℝ) (q : ℍ) (a b c d : Frame) (v : SU2) : ℝ :=
  (score s a q v^4+score s b q v^4+score s c q v^4+score s d q v^4)/4+
  2*s*(score s a q v^2+score s b q v^2+score s c q v^2+score s d q v^2)+3*s^2+3*s

lemma responseEnvelope_nonneg {s : ℝ} (hs : 0≤s) (q : ℍ) (a b c d : Frame) (v : SU2) :
    0≤responseEnvelope s q a b c d v := by unfold responseEnvelope;positivity



lemma responseEnvelope_half_integral {s : ℝ} (hs : 1≤s) (q : ℍ) (hq : ‖q‖≤1) (a b c d : Frame) :
    (∫v : SU2,responseEnvelope s q a b c d v*rho (s/2) q v)≤34*s^2 := by
  have hs0 : 0≤s := le_trans (by norm_num) hs
  have h2 (e : Frame) : (∫v : SU2,score s e q v^2*rho (s/2) q v)≤2*s := by
    have h:=half_evenMoment hs0 q hq e 1
    norm_num [momentBudget] at h
    exact h
  have h4 (e : Frame) : (∫v : SU2,score s e q v^4*rho (s/2) q v)≤12*s^2 := by
    have h:=half_evenMoment hs0 q hq e 2
    norm_num [momentBudget] at h
    exact h
  have he (v : SU2) : responseEnvelope s q a b c d v*rho (s/2) q v=
    (1/4:ℝ)*(score s a q v^4*rho (s/2) q v+score s b q v^4*rho (s/2) q v+
      score s c q v^4*rho (s/2) q v+score s d q v^4*rho (s/2) q v)+
    (2*s)*(score s a q v^2*rho (s/2) q v+score s b q v^2*rho (s/2) q v+
      score s c q v^2*rho (s/2) q v+score s d q v^2*rho (s/2) q v)+
    (3*s^2+3*s)*rho (s/2) q v := by unfold responseEnvelope;ring
  simp_rw [he]
  repeat' rw [integral_add (ci (by fun_prop)) (ci (by fun_prop))]
  simp only [integral_const_mul,integral_rho,mul_one]
  repeat' rw [integral_add (ci (by fun_prop)) (ci (by fun_prop))]
  have hh2 := add_le_add (add_le_add (add_le_add (h2 a) (h2 b)) (h2 c)) (h2 d)
  have hh4 := add_le_add (add_le_add (add_le_add (h4 a) (h4 b)) (h4 c)) (h4 d)
  have hmul := mul_le_mul_of_nonneg_left hh2 (show 0≤2*s by positivity)
  nlinarith only [hmul,hh4,mul_nonneg hs0 (sub_nonneg.mpr hs)]


private lemma integral_weighted_test_bound (f w χ : SU2 → ℝ) (C K : ℝ)
    (hf : Continuous f) (hw : Continuous w) (hχ : Continuous χ)
    (hf0 : ∀v,0≤f v) (hC : 0≤C) (htest : ∀v,χ v≤C*w v)
    (hmoment : (∫v : SU2,w v*f v)≤K) : (∫v : SU2,χ v*f v)≤C*K := by
  have hi:=integral_mono (ci (hχ.mul hf)) (ci (continuous_const.mul (hw.mul hf)))
    (fun v=>(mul_le_mul_of_nonneg_right (htest v) (hf0 v)).trans_eq (mul_assoc _ _ _))
  simp only [Pi.mul_apply] at hi
  rw [integral_const_mul] at hi
  exact hi.trans (mul_le_mul_of_nonneg_left hmoment hC)


open Mettapedia.Analysis
/-- Frames are listed in the order in which derivatives are taken. -/
def outputWord (as : List Frame) (f : SU2 → ℝ) : SU2 → ℝ :=
  as.foldl (fun f a => outputDerivative a f) f

section ChainRule
variable (s : ℝ) (q : ℍ) (g : ℕ → SU2 → ℝ)
  (hg : ∀ k, k<4 → ∀ (a : Frame) (v : SU2),
    HasDerivAt (fun t : ℝ => g k (flow a t*v)) (g (k+1) v*mark s a.1 q v) 0)

include hg

lemma outputWord_one (a : Frame) (v : SU2) :
    outputWord [a] (g 0) v=g 1 v*mark s a.1 q v := (hg 0 (by omega) a v).deriv

lemma outputWord_two (a b : Frame) (v : SU2) :
    outputWord [a,b] (g 0) v=
      g 2 v*mark s a.1 q v*mark s b.1 q v+g 1 v*mark s (a.1*b.1) q v := by
  change deriv (fun t : ℝ => outputWord [a] (g 0) (flow b t*v)) 0=_
  simp_rw [outputWord_one s q g hg]
  convert! ((hg 1 (by omega) b v).mul (hasDerivAt_mark_flow s a.1 b q v)).deriv using 1
  simp only [flow_zero,one_mul]
  ring

lemma outputWord_three (a b c : Frame) (v : SU2) :
    outputWord [a,b,c] (g 0) v=
      g 3 v*mark s a.1 q v*mark s b.1 q v*mark s c.1 q v+
      g 2 v*mark s (a.1*b.1) q v*mark s c.1 q v+
      g 2 v*mark s (a.1*c.1) q v*mark s b.1 q v+
      g 2 v*mark s a.1 q v*mark s (b.1*c.1) q v+
      g 1 v*mark s (a.1*b.1*c.1) q v := by
  change deriv (fun t : ℝ => outputWord [a,b] (g 0) (flow c t*v)) 0=_
  simp_rw [outputWord_two s q g hg]
  convert! ((((hg 2 (by omega) c v).mul (hasDerivAt_mark_flow s a.1 c q v)).mul
      (hasDerivAt_mark_flow s b.1 c q v)).add
      ((hg 1 (by omega) c v).mul (hasDerivAt_mark_flow s (a.1*b.1) c q v))).deriv using 1
  simp only [Pi.mul_apply,flow_zero,one_mul]
  ring

lemma outputWord_four (a b c d : Frame) (v : SU2) :
    outputWord [a,b,c,d] (g 0) v=
      g 4 v*mark s a.1 q v*mark s b.1 q v*mark s c.1 q v*mark s d.1 q v+
      g 3 v*mark s (a.1*b.1) q v*mark s c.1 q v*mark s d.1 q v+
      g 3 v*mark s (a.1*c.1) q v*mark s b.1 q v*mark s d.1 q v+
      g 3 v*mark s a.1 q v*mark s (b.1*c.1) q v*mark s d.1 q v+
      g 2 v*mark s (a.1*b.1*c.1) q v*mark s d.1 q v+
      g 3 v*mark s (a.1*d.1) q v*mark s b.1 q v*mark s c.1 q v+
      g 3 v*mark s a.1 q v*mark s (b.1*d.1) q v*mark s c.1 q v+
      g 3 v*mark s a.1 q v*mark s b.1 q v*mark s (c.1*d.1) q v+
      g 2 v*mark s (a.1*b.1*d.1) q v*mark s c.1 q v+
      g 2 v*mark s (a.1*b.1) q v*mark s (c.1*d.1) q v+
      g 2 v*mark s (a.1*c.1*d.1) q v*mark s b.1 q v+
      g 2 v*mark s (a.1*c.1) q v*mark s (b.1*d.1) q v+
      g 2 v*mark s (a.1*d.1) q v*mark s (b.1*c.1) q v+
      g 2 v*mark s a.1 q v*mark s (b.1*c.1*d.1) q v+
      g 1 v*mark s (a.1*b.1*c.1*d.1) q v := by
  change deriv (fun t : ℝ => outputWord [a,b,c] (g 0) (flow d t*v)) 0=_
  simp_rw [outputWord_three s q g hg]
  have h1:=hasDerivAt_mark_flow s a.1 d q v
  have h2:=hasDerivAt_mark_flow s b.1 d q v
  have h3:=hasDerivAt_mark_flow s c.1 d q v
  have h12:=hasDerivAt_mark_flow s (a.1*b.1) d q v
  have h13:=hasDerivAt_mark_flow s (a.1*c.1) d q v
  have h23:=hasDerivAt_mark_flow s (b.1*c.1) d q v
  have h123:=hasDerivAt_mark_flow s (a.1*b.1*c.1) d q v
  have hg1:=hg 1 (by omega) d v
  have hg2:=hg 2 (by omega) d v
  have hg3:=hg 3 (by omega) d v
  convert! ((((((hg3.mul h1).mul h2).mul h3).add
    ((hg2.mul h12).mul h3)).add ((hg2.mul h13).mul h2)).add
    ((hg2.mul h1).mul h23) |>.add (hg1.mul h123)).deriv using 1
  simp only [Pi.mul_apply,flow_zero,one_mul]
  ring
end ChainRule

/-- Scalar jets of the complementary cutoff after an affine change of variable. -/
def badScalarJet (b c : ℝ) : ℕ → ℝ → ℝ
  | 0, x => 1-PolynomialCutoff.cutoff (c+b*x)
  | k+1, x => -b^(k+1)*PolynomialCutoff.jet (k+1) (c+b*x)

lemma hasDerivAt_badScalarJet (b c : ℝ) (k : ℕ) (hk : k<4) (x : ℝ) :
    HasDerivAt (badScalarJet b c k) (badScalarJet b c (k+1) x) x := by
  have ha : HasDerivAt (fun y : ℝ => c+b*y) b x :=
    by simpa using ((hasDerivAt_id x).const_mul b).const_add c
  cases k with
  | zero =>
    have hh := ((PolynomialCutoff.hasDerivAt_jet 0 (by omega) (c+b*x)).comp x ha).const_sub 1
    convert! hh using 1
    simp [badScalarJet]
    ring
  | succ k =>
    have hh := ((PolynomialCutoff.hasDerivAt_jet (k+1) (by omega) (c+b*x)).comp x ha).const_mul (-b^(k+1))
    convert! hh using 1
    simp only [badScalarJet,pow_succ];ring

lemma continuous_badScalarJet (b c : ℝ) (k : ℕ) (hk : k≤4) :
    Continuous (badScalarJet b c k) := by
  cases k with
  | zero =>
    exact continuous_const.sub
      ((PolynomialCutoff.continuous_jet 0 (by omega)).comp (continuous_const.add (continuous_const.mul continuous_id)))
  | succ k =>
    exact continuous_const.mul
      ((PolynomialCutoff.continuous_jet (k+1) hk).comp (continuous_const.add (continuous_const.mul continuous_id)))

lemma badScalarJet_bound {b : ℝ} (hb : |b|≤1) (c : ℝ) (k : ℕ) (hk : k≤4) (x : ℝ) :
    |badScalarJet b c k x|≤2000000 := by
  cases k with
  | zero =>
    have hh:=PolynomialCutoff.cutoff_bounds (c+b*x)
    simp only [badScalarJet,abs_le]
    constructor <;> linarith only [hh.1,hh.2]
  | succ k =>
    have hh:=PolynomialCutoff.iteratedDeriv_bound (k+1) hk (c+b*x)
    rw [PolynomialCutoff.iteratedDeriv_cutoff (k+1) hk] at hh
    simp only [badScalarJet,abs_mul,abs_neg,abs_pow]
    exact (mul_le_mul (pow_le_one₀ (abs_nonneg b) hb) hh (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)

lemma badScalarJet_zero {b c x : ℝ} (hx : c+b*x≤0) (k : ℕ) (hk : k≤4) :
    badScalarJet b c k x=0 := by
  cases k with
  | zero => simp only [badScalarJet,PolynomialCutoff.cutoff_of_nonpos hx,sub_self]
  | succ k =>
    have hz : PolynomialCutoff.jet (k+1) (c+b*x)=0 := by
      change (if c+b*x≤0 then (if k+1=0 then (1:ℝ) else 0) else _)=0
      simp [hx]
    simp [badScalarJet,hz]

/-- Exponential times the binomial jet of the actual complementary cutoff. -/
def weightedScalarJet (b c : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  Real.exp x * ∑i∈Finset.range (k+1), (Nat.choose k i : ℝ)*badScalarJet b c i x

lemma hasDerivAt_weightedScalarJet (b c : ℝ) (k : ℕ) (hk : k<4) (x : ℝ) :
    HasDerivAt (weightedScalarJet b c k) (weightedScalarJet b c (k+1) x) x := by
  have h0:=hasDerivAt_badScalarJet b c 0 (by omega) x
  have h1:=hasDerivAt_badScalarJet b c 1 (by omega) x
  have h2:=hasDerivAt_badScalarJet b c 2 (by omega) x
  have h3:=hasDerivAt_badScalarJet b c 3 (by omega) x
  interval_cases k
  · convert! (Real.hasDerivAt_exp x).mul h0 using 1 <;>
      (try funext y) <;> (simp [weightedScalarJet,Finset.sum_range_succ,Nat.choose,Pi.mul_apply]; all_goals ring)
  · convert! (Real.hasDerivAt_exp x).mul (h0.add h1) using 1 <;>
      (try funext y) <;> (simp [weightedScalarJet,Finset.sum_range_succ,Nat.choose,Pi.mul_apply,Pi.add_apply]; all_goals ring)
  · convert! (Real.hasDerivAt_exp x).mul ((h0.add (h1.const_mul 2)).add h2) using 1 <;>
      (try funext y) <;> (simp [weightedScalarJet,Finset.sum_range_succ,Nat.choose,Pi.mul_apply,Pi.add_apply]; all_goals ring)
  · convert! (Real.hasDerivAt_exp x).mul (((h0.add (h1.const_mul 3)).add (h2.const_mul 3)).add h3) using 1 <;>
      (try funext y) <;> (simp [weightedScalarJet,Finset.sum_range_succ,Nat.choose,Pi.mul_apply,Pi.add_apply]; all_goals ring)

lemma continuous_weightedScalarJet (b c : ℝ) (k : ℕ) (hk : k≤4) :
    Continuous (weightedScalarJet b c k) := by
  apply Real.continuous_exp.mul
  apply continuous_finsetSum
  intro i hi
  exact continuous_const.mul (continuous_badScalarJet b c i (by have := mem_range.mp hi;omega))

lemma weightedScalarJet_bound {b : ℝ} (hb : |b|≤1) (c : ℝ) (k : ℕ) (hk : k≤4) (x : ℝ) :
    |weightedScalarJet b c k x|≤32000000*Real.exp x := by
  have hh : |∑i∈Finset.range (k+1),(Nat.choose k i:ℝ)*badScalarJet b c i x|≤32000000 := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _≤∑i∈Finset.range (k+1),(Nat.choose k i:ℝ)*2000000 := by
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_left (badScalarJet_bound hb c i (by have := mem_range.mp hi;omega) x) (Nat.cast_nonneg _)
      _≤32000000 := by interval_cases k <;> norm_num [Finset.sum_range_succ,Nat.choose]
  simpa only [weightedScalarJet,abs_mul,abs_of_pos (Real.exp_pos _),mul_comm] using
    mul_le_mul_of_nonneg_left hh (Real.exp_pos x).le

lemma weightedScalarJet_zero {b c x : ℝ} (hx : c+b*x≤0) (k : ℕ) (hk : k≤4) :
    weightedScalarJet b c k x=0 := by
  unfold weightedScalarJet
  have hz : ∑i∈Finset.range (k+1),(Nat.choose k i:ℝ)*badScalarJet b c i x=0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [badScalarJet_zero hx i (by have := mem_range.mp hi;omega),mul_zero]
  rw [hz,mul_zero]

def cutoffKernelJet (s δ : ℝ) (q : ℍ) (k : ℕ) (v : SU2) : ℝ :=
  weightedScalarJet (-(s*δ)⁻¹) (‖q‖/δ-1) k (mark s 1 q v)/Z s q

lemma hasDerivAt_cutoffKernelJet (s δ : ℝ) (q : ℍ) (k : ℕ) (hk : k<4)
    (a : Frame) (v : SU2) :
    HasDerivAt (fun t : ℝ => cutoffKernelJet s δ q k (flow a t*v))
      (cutoffKernelJet s δ q (k+1) v*mark s a.1 q v) 0 := by
  have hd : HasDerivAt (fun t : ℝ => mark s 1 q (flow a t*v)) (mark s a.1 q v) 0 :=
    by simpa only [one_mul] using hasDerivAt_mark_flow s 1 a q v
  have hf : HasDerivAt (weightedScalarJet (-(s*δ)⁻¹) (‖q‖/δ-1) k)
      (weightedScalarJet (-(s*δ)⁻¹) (‖q‖/δ-1) (k+1) (mark s 1 q v))
      (mark s 1 q (flow a 0*v)) := by
    simpa only [flow_zero,one_mul] using
      hasDerivAt_weightedScalarJet (-(s*δ)⁻¹) (‖q‖/δ-1) k hk (mark s 1 q v)
  have hh := (hf.comp (0:ℝ) (h := fun t => mark s 1 q (flow a t*v)) hd).div_const (Z s q)
  convert! hh using 1
  unfold cutoffKernelJet
  ring

lemma continuous_cutoffKernelJet (s δ : ℝ) (q : ℍ) (k : ℕ) (hk : k≤4) :
    Continuous (cutoffKernelJet s δ q k) :=
  ((continuous_weightedScalarJet _ _ k hk).comp (continuous_mark s 1 q)).div_const _

lemma cutoff_slope_bound {s δ : ℝ} (h : 1≤s*δ) : |-(s*δ)⁻¹|≤1 := by
  rw [abs_neg,abs_of_pos (inv_pos.mpr (by linarith only [h]))]
  exact inv_le_one_of_one_le₀ h

lemma cutoffKernelJet_bound {s δ : ℝ} (h : 1≤s*δ) (q : ℍ) (k : ℕ) (hk : k≤4) (v : SU2) :
    |cutoffKernelJet s δ q k v|≤32000000*rho s q v := by
  unfold cutoffKernelJet
  rw [abs_div,abs_of_pos (Z_pos s q)]
  apply (div_le_div_of_nonneg_right (weightedScalarJet_bound (cutoff_slope_bound h) _ k hk _) (Z_pos s q).le).trans_eq
  simp only [rho,weight,ContinuousMap.coe_mk,mark,one_mul]
  ring

lemma cutoff_argument {s δ : ℝ} (hs : s≠0) (hδ : δ≠0) (q : ℍ) (v : SU2) :
    (‖q‖/δ-1)+(-(s*δ)⁻¹)*mark s 1 q v=(‖q‖-pairing v q)/δ-1 := by
  simp only [mark,one_mul]
  field_simp
  ring

lemma cutoffKernelJet_zero {s δ : ℝ} (hs : 0<s) (hδ : 0<δ) (q : ℍ) (v : SU2)
    (hv : ‖q‖-pairing v q≤δ) (k : ℕ) (hk : k≤4) : cutoffKernelJet s δ q k v=0 := by
  unfold cutoffKernelJet
  have hh : (‖q‖/δ-1)+(-(s*δ)⁻¹)*mark s 1 q v≤0 := by
    rw [cutoff_argument hs.ne' hδ.ne']
    linarith only [(div_le_one hδ).mpr hv]
  rw [weightedScalarJet_zero hh k hk,zero_div]

lemma cutoffKernelJet_zero_eq {s δ : ℝ} (hs : s≠0) (hδ : δ≠0) (q : ℍ) (v : SU2) :
    cutoffKernelJet s δ q 0 v=rho s q v*(1-PolynomialCutoff.cutoff ((‖q‖-pairing v q)/δ-1)) := by
  simp only [cutoffKernelJet,weightedScalarJet,Finset.sum_range_succ,Finset.sum_range_zero,
    Nat.choose_zero_right,Nat.cast_one,one_mul,zero_add,badScalarJet]
  rw [cutoff_argument hs hδ]
  simp only [mark,one_mul,rho,weight,ContinuousMap.coe_mk]
  ring


def fourthTerms (s : ℝ) (q : ℍ) (a b c d : Frame) (v : SU2) : List (ℕ×ℝ) :=
  [(4, mark s (a.1) q v*mark s (b.1) q v*mark s (c.1) q v*mark s (d.1) q v),
   (3, mark s (a.1*b.1) q v*mark s (c.1) q v*mark s (d.1) q v),
   (3, mark s (a.1*c.1) q v*mark s (b.1) q v*mark s (d.1) q v),
   (3, mark s (a.1) q v*mark s (b.1*c.1) q v*mark s (d.1) q v),
   (2, mark s (a.1*b.1*c.1) q v*mark s (d.1) q v),
   (3, mark s (a.1*d.1) q v*mark s (b.1) q v*mark s (c.1) q v),
   (3, mark s (a.1) q v*mark s (b.1*d.1) q v*mark s (c.1) q v),
   (3, mark s (a.1) q v*mark s (b.1) q v*mark s (c.1*d.1) q v),
   (2, mark s (a.1*b.1*d.1) q v*mark s (c.1) q v),
   (2, mark s (a.1*b.1) q v*mark s (c.1*d.1) q v),
   (2, mark s (a.1*c.1*d.1) q v*mark s (b.1) q v),
   (2, mark s (a.1*c.1) q v*mark s (b.1*d.1) q v),
   (2, mark s (a.1*d.1) q v*mark s (b.1*c.1) q v),
   (2, mark s (a.1) q v*mark s (b.1*c.1*d.1) q v),
   (1, mark s (a.1*b.1*c.1*d.1) q v)]

lemma fourthTerms_order (s : ℝ) (q : ℍ) (a b c d : Frame) (v : SU2)
    (t : ℕ×ℝ) (ht : t∈fourthTerms s q a b c d v) : t.1≤4 := by
  simp only [fourthTerms,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht <;> subst t <;> norm_num

lemma fourthTerms_envelope {s : ℝ} (hs : 0≤s) (q : ℍ) (hq : ‖q‖≤1)
    (a b c d : Frame) (v : SU2) :
    ((fourthTerms s q a b c d v).map (fun t=>|t.2|)).sum≤responseEnvelope s q a b c d v := by
  have h0:=abs_four (mark s (a.1) q v) (mark s (b.1) q v) (mark s (c.1) q v) (mark s (d.1) q v)
  have h1:=contact_pair hs (x:=mark s (c.1) q v) (y:=mark s (d.1) q v) (mark_bound hs (a.1*b.1) q hq v)
  have h2:=contact_pair hs (x:=mark s (b.1) q v) (y:=mark s (d.1) q v) (mark_bound hs (a.1*c.1) q hq v)
  have h3:=contact_pair hs (x:=mark s (a.1) q v) (y:=mark s (d.1) q v) (mark_bound hs (b.1*c.1) q hq v)
  have h4:=contact_pair hs (x:=mark s (b.1) q v) (y:=mark s (c.1) q v) (mark_bound hs (a.1*d.1) q hq v)
  have h5:=contact_pair hs (x:=mark s (a.1) q v) (y:=mark s (c.1) q v) (mark_bound hs (b.1*d.1) q hq v)
  have h6:=contact_pair hs (x:=mark s (a.1) q v) (y:=mark s (b.1) q v) (mark_bound hs (c.1*d.1) q hq v)
  have h7:=contact_single hs (x:=mark s (d.1) q v) (mark_bound hs (a.1*b.1*c.1) q hq v)
  have h8:=contact_single hs (x:=mark s (c.1) q v) (mark_bound hs (a.1*b.1*d.1) q hq v)
  have h9:=contact_single hs (x:=mark s (b.1) q v) (mark_bound hs (a.1*c.1*d.1) q hq v)
  have h10:=contact_single hs (x:=mark s (a.1) q v) (mark_bound hs (b.1*c.1*d.1) q hq v)
  have h11:=contact_two hs (mark_bound hs (a.1*b.1) q hq v) (mark_bound hs (c.1*d.1) q hq v)
  have h12:=contact_two hs (mark_bound hs (a.1*c.1) q hq v) (mark_bound hs (b.1*d.1) q hq v)
  have h13:=contact_two hs (mark_bound hs (a.1*d.1) q hq v) (mark_bound hs (b.1*c.1) q hq v)
  have h14:=mark_bound hs (a.1*b.1*c.1*d.1) q hq v
  simp only [abs_mul,mark_generator] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 ⊢
  unfold responseEnvelope
  simp only [fourthTerms,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,abs_mul,mark_generator] at ⊢
  nlinarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14]

private lemma abs_list_weighted {ι : Type*} (xs : List ι) (f t : ι → ℝ) (B : ℝ)
    (h : ∀x∈xs,|f x|≤B) : |(xs.map (fun x=>f x*t x)).sum|≤B*(xs.map (fun x=>|t x|)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,mul_add]
    apply (abs_add_le _ _).trans
    apply add_le_add
    · rw [abs_mul];exact mul_le_mul_of_nonneg_right (h x (by simp)) (abs_nonneg _)
    · exact ih (fun y hy=>h y (by simp [hy]))

lemma outputWord_four_sum (s : ℝ) (q : ℍ) (g : ℕ → SU2 → ℝ)
    (hg : ∀ k, k<4 → ∀ (a : Frame) (v : SU2),
      HasDerivAt (fun t : ℝ => g k (flow a t*v)) (g (k+1) v*mark s a.1 q v) 0)
    (a b c d : Frame) (v : SU2) :
    outputWord [a,b,c,d] (g 0) v=
      ((fourthTerms s q a b c d v).map (fun t=>g t.1 v*t.2)).sum := by
  rw [outputWord_four s q g hg]
  simp only [fourthTerms,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  ring

lemma outputWord_four_envelope {s : ℝ} (hs : 0≤s) (q : ℍ) (hq : ‖q‖≤1)
    (g : ℕ → SU2 → ℝ)
    (hg : ∀ k, k<4 → ∀ (a : Frame) (v : SU2),
      HasDerivAt (fun t : ℝ => g k (flow a t*v)) (g (k+1) v*mark s a.1 q v) 0)
    {B : ℝ} (hB : 0≤B) (hbound : ∀k≤4,∀v,|g k v|≤B*rho s q v)
    (a b c d : Frame) (v : SU2) :
    |outputWord [a,b,c,d] (g 0) v|≤B*(rho s q v*responseEnvelope s q a b c d v) := by
  rw [outputWord_four_sum s q g hg]
  apply (abs_list_weighted _ (fun t=>g t.1 v) Prod.snd (B*rho s q v)
    (fun t ht=>hbound t.1 (fourthTerms_order s q a b c d v t ht) v)).trans
  exact (mul_le_mul_of_nonneg_left (fourthTerms_envelope hs q hq a b c d v)
    (mul_nonneg hB (rho_pos s q v).le)).trans_eq (mul_assoc _ _ _)

lemma response4_envelope {s : ℝ} (hs : 0≤s) (q : ℍ) (hq : ‖q‖≤1) (a b c d : Frame) (v : SU2) :
    |response4 s q a b c d v|≤rho s q v*responseEnvelope s q a b c d v := by
  have h:=outputWord_four_envelope hs q hq (fun _=>rho s q)
    (fun _ _ e w=>hasDerivAt_rho_flow s e q w) (B:=1) zero_le_one
    (fun _ _ w=>by rw [abs_of_pos (rho_pos s q w),one_mul]) a b c d v
  simpa only [outputWord,List.foldl_cons,List.foldl_nil,response4,response3,response2,response1,one_mul] using h

lemma response4_exponential_moment {s : ℝ} (hs : 1≤s) (q : ℍ) (hq : ‖q‖≤1) (a b c d : Frame) :
    (∫v : SU2,Real.exp (s*(‖q‖-pairing v q)/2)*|response4 s q a b c d v|)≤
      34*s^2*Real.exp 8 := by
  have hs0 : 0≤s := le_trans (by norm_num) hs
  have he (v : SU2) : Real.exp (s*(‖q‖-pairing v q)/2)*|response4 s q a b c d v|≤
      tiltRatio s q*(responseEnvelope s q a b c d v*rho (s/2) q v) := by
    calc
      _≤Real.exp (s*(‖q‖-pairing v q)/2)*(rho s q v*responseEnvelope s q a b c d v) :=
        mul_le_mul_of_nonneg_left (response4_envelope hs0 q hq a b c d v) (Real.exp_pos _).le
      _=_ := by rw [←mul_assoc,tilted_rho];ring
  have hi := integral_mono (ci (by simp_rw [response4_eq];fun_prop))
    (ci (by unfold responseEnvelope;fun_prop)) he
  rw [integral_const_mul] at hi
  exact hi.trans ((mul_le_mul_of_nonneg_left (responseEnvelope_half_integral hs q hq a b c d)
    (tiltRatio_pos s q).le).trans ((mul_le_mul_of_nonneg_right (tiltRatio_le hs0 q)
      (by positivity : 0≤34*s^2)).trans_eq (by ring)))

lemma cutoff_response4_bound {s δ : ℝ} (hs : 0≤s) (hδ : 1≤s*δ) (q : ℍ) (hq : ‖q‖≤1)
    (a b c d : Frame) (v : SU2) :
    |outputWord [a,b,c,d] (cutoffKernelJet s δ q 0) v|≤
      32000000*(rho s q v*responseEnvelope s q a b c d v) :=
  outputWord_four_envelope hs q hq (cutoffKernelJet s δ q)
    (hasDerivAt_cutoffKernelJet s δ q) (by norm_num) (cutoffKernelJet_bound hδ q) a b c d v

lemma cutoff_response4_zero {s δ : ℝ} (hs : 0<s) (hδ : 0<δ) (q : ℍ)
    (a b c d : Frame) (v : SU2) (hv : ‖q‖-pairing v q≤δ) :
    outputWord [a,b,c,d] (cutoffKernelJet s δ q 0) v=0 := by
  rw [outputWord_four_sum s q (cutoffKernelJet s δ q) (hasDerivAt_cutoffKernelJet s δ q)]
  apply List.sum_eq_zero
  intro y hy
  obtain ⟨t,ht,rfl⟩:=List.mem_map.mp hy
  rw [cutoffKernelJet_zero hs hδ q v hv t.1 (fourthTerms_order s q a b c d v t ht),zero_mul]

lemma continuous_cutoff_response4 (s δ : ℝ) (q : ℍ) (a b c d : Frame) :
    Continuous (outputWord [a,b,c,d] (cutoffKernelJet s δ q 0)) := by
  have h1:=continuous_cutoffKernelJet s δ q 1 (by omega)
  have h2:=continuous_cutoffKernelJet s δ q 2 (by omega)
  have h3:=continuous_cutoffKernelJet s δ q 3 (by omega)
  have h4:=continuous_cutoffKernelJet s δ q 4 (by omega)
  change Continuous (fun v=>outputWord [a,b,c,d] (cutoffKernelJet s δ q 0) v)
  simp_rw [outputWord_four s q (cutoffKernelJet s δ q) (hasDerivAt_cutoffKernelJet s δ q)]
  fun_prop

lemma responseEnvelope_exponential_moment {s : ℝ} (hs : 1≤s) (q : ℍ) (hq : ‖q‖≤1)
    (a b c d : Frame) :
    (∫v : SU2,Real.exp (s*(‖q‖-pairing v q)/2)*(rho s q v*responseEnvelope s q a b c d v))≤
      34*s^2*Real.exp 8 := by
  have he (v : SU2) : Real.exp (s*(‖q‖-pairing v q)/2)*(rho s q v*responseEnvelope s q a b c d v)=
      tiltRatio s q*(responseEnvelope s q a b c d v*rho (s/2) q v) := by
    rw [←mul_assoc,tilted_rho];ring
  simp_rw [he]
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (responseEnvelope_half_integral hs q hq a b c d) (tiltRatio_pos s q).le).trans
    ((mul_le_mul_of_nonneg_right (tiltRatio_le (by linarith only [hs]) q) (by positivity : 0≤34*s^2)).trans_eq (by ring))

private lemma integral_of_pointwise_envelope (f w : SU2 → ℝ) (C K : ℝ)
    (hf : Continuous f) (hw : Continuous w) (hC : 0≤C)
    (h : ∀v,f v≤C*w v) (hm : (∫v : SU2,w v)≤K) : (∫v : SU2,f v)≤C*K := by
  have hi:=integral_mono (ci hf) (ci (continuous_const.mul hw)) h
  simp only [Pi.mul_apply] at hi
  rw [integral_const_mul] at hi
  exact hi.trans (mul_le_mul_of_nonneg_left hm hC)

lemma cutoff_response4_tail {s δ : ℝ} (hs : 1≤s) (hδ : 1≤s*δ) (q : ℍ) (hq : ‖q‖≤1)
    (a b c d : Frame) :
    (∫v : SU2,|outputWord [a,b,c,d] (cutoffKernelJet s δ q 0) v|)≤
      1088000000*s^2*Real.exp (8-s*δ/2) := by
  have hs0 : 0<s := by linarith only [hs]
  have hδ0 : 0<δ := (mul_pos_iff_of_pos_left hs0).mp (by linarith only [hδ])
  have he (v : SU2) : |outputWord [a,b,c,d] (cutoffKernelJet s δ q 0) v|≤
      (32000000*Real.exp (-s*δ/2)) *
        (Real.exp (s*(‖q‖-pairing v q)/2)*(rho s q v*responseEnvelope s q a b c d v)) := by
    by_cases hv : ‖q‖-pairing v q≤δ
    · rw [cutoff_response4_zero hs0 hδ0 q a b c d v hv,abs_zero]
      exact mul_nonneg (by positivity) (mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (rho_pos s q v).le (responseEnvelope_nonneg hs0.le q a b c d v)))
    · have hx : (1:ℝ)≤Real.exp (-s*δ/2)*Real.exp (s*(‖q‖-pairing v q)/2) := by
        rw [←Real.exp_add]
        apply Real.one_le_exp_iff.mpr
        have hh:=mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge hv)) hs0.le
        linarith only [hh]
      apply (cutoff_response4_bound hs0.le hδ q hq a b c d v).trans
      have hh:=mul_le_mul_of_nonneg_right hx
        (mul_nonneg (by norm_num : (0:ℝ)≤32000000)
          (mul_nonneg (rho_pos s q v).le (responseEnvelope_nonneg hs0.le q a b c d v)))
      simpa only [one_mul] using hh.trans_eq (by ring)
  have hw : Continuous (fun v : SU2=>Real.exp (s*(‖q‖-pairing v q)/2)*
      (rho s q v*responseEnvelope s q a b c d v)) := by unfold responseEnvelope;fun_prop
  have hi:=integral_of_pointwise_envelope _ _ _ _ (continuous_cutoff_response4 s δ q a b c d).abs hw
    (by positivity) he (responseEnvelope_exponential_moment hs q hq a b c d)
  apply hi.trans_eq
  rw [Real.exp_sub,show -s*δ/2= -(s*δ/2) by ring,Real.exp_neg]
  ring

section CurrentPrior
variable {X : Type} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]

lemma prior_cutoff_response4_tail {s δ : ℝ} (hs : 1≤s) (hδ : 1≤s*δ)
    (Q : C(X,ℍ)) (hQ : ∀x,‖Q x‖≤1) (a b c d : Frame) (A : C(X,ℝ)) :
    (∫x,(∫v : SU2,|A x| * |outputWord [a,b,c,d] (cutoffKernelJet s δ (Q x) 0) v|) ∂μ)≤
      (1088000000*s^2*Real.exp (8-s*δ/2))*(∫x,|A x| ∂μ) := by
  simp_rw [integral_const_mul]
  calc
    _≤∫x,|A x| * (1088000000*s^2*Real.exp (8-s*δ/2)) ∂μ := by
      apply integral_mono_of_nonneg
      · exact ae_of_all _ (fun x=>mul_nonneg (abs_nonneg _) (integral_nonneg (fun _=>abs_nonneg _)))
      · exact (A.continuous.abs.mul continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      · exact ae_of_all _ (fun x=>mul_le_mul_of_nonneg_left
          (cutoff_response4_tail hs hδ (Q x) (hQ x) a b c d) (abs_nonneg _))
    _=_ := by rw [integral_mul_const];ring

end CurrentPrior

open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonAveragedBlock SU2WilsonAveragedPaths

lemma actual_prior_thermal_cutoff_response4_tail {β₀ β p : ℝ}
    (hβ₀ : 1≤β₀) (hwindow : β₀/2≤β) (hβ : β≤β₀) (hp : 2≤p^2) (n : ℕ)
    (μ : Measure (Field (doubleIndex n))) [IsProbabilityMeasure μ]
    (l : Link 4 n) (a b c d : Frame) :
    (∫U,(∫v : SU2,|outputWord [a,b,c,d] (cutoffKernelJet (4*β₀) (p^2/(8*β)) (mean U l) 0) v|) ∂μ)≤
      69632000000*β^2*Real.exp (8-p^2/4) := by
  have hb : 0<β := by linarith only [hβ₀,hwindow]
  have hs : 1≤4*β₀ := by linarith only [hβ₀]
  have hcost : p^2/2≤(4*β₀)*(p^2/(8*β)) := by
    rw [show (4*β₀)*(p^2/(8*β))=β₀*p^2/(2*β) by field_simp;ring]
    apply (le_div_iff₀ (by positivity : (0:ℝ)<2*β)).mpr
    have hm:=mul_le_mul_of_nonneg_right hβ (sq_nonneg p)
    nlinarith only [hm]
  have hd : 1≤(4*β₀)*(p^2/(8*β)) := by linarith only [hp,hcost]
  have hh:=prior_cutoff_response4_tail μ hs hd
    ⟨fun U=>mean U l,continuous_mean l⟩ (fun U=>norm_mean_le U l) a b c d 1
  simp only [ContinuousMap.one_apply,abs_one,one_mul,integral_const,probReal_univ,smul_eq_mul,mul_one,
    ContinuousMap.coe_mk] at hh
  apply hh.trans
  have hcoef : 1088000000*(4*β₀)^2≤69632000000*β^2 := by
    nlinarith only [sq_le_sq₀ (by linarith only [hβ₀] : 0≤4*β₀)
      (by positivity : 0≤8*β) |>.mpr (by linarith only [hwindow] : 4*β₀≤8*β)]
  exact mul_le_mul hcoef (Real.exp_le_exp.mpr (by linarith only [hcost]))
    (Real.exp_pos _).le (by positivity)

/-- The actual normalized kernel with its complementary mismatch cutoff. -/
def badKernel (s δ : ℝ) (q : ℍ) (v : SU2) : ℝ :=
  rho s q v*(1-PolynomialCutoff.cutoff ((‖q‖-pairing v q)/δ-1))

lemma badKernel_nonneg (s δ : ℝ) (q : ℍ) (v : SU2) : 0≤badKernel s δ q v :=
  mul_nonneg (rho_pos s q v).le (sub_nonneg.mpr (PolynomialCutoff.cutoff_bounds _).2)

lemma badKernel_le_rho (s δ : ℝ) (q : ℍ) (v : SU2) : badKernel s δ q v≤rho s q v := by
  exact (mul_le_mul_of_nonneg_left
    (sub_le_self 1 (PolynomialCutoff.cutoff_bounds _).1) (rho_pos s q v).le).trans_eq (mul_one _)

lemma badKernel_eq_zero {δ : ℝ} (hδ : 0<δ) (s : ℝ) (q : ℍ) (v : SU2)
    (hv : ‖q‖-pairing v q≤δ) : badKernel s δ q v=0 := by
  unfold badKernel
  rw [PolynomialCutoff.cutoff_of_nonpos (by linarith only [(div_le_one hδ).mpr hv]),sub_self,mul_zero]

lemma badKernel_eq_rho {δ : ℝ} (hδ : 0<δ) (s : ℝ) (q : ℍ) (v : SU2)
    (hv : 2*δ≤‖q‖-pairing v q) : badKernel s δ q v=rho s q v := by
  unfold badKernel
  rw [PolynomialCutoff.cutoff_of_one_le (by
    have hh:=(le_div_iff₀ hδ).mpr hv
    linarith only [hh]),sub_zero,mul_one]

lemma cutoffKernelJet_eq_badKernel {s δ : ℝ} (hs : s≠0) (hδ : δ≠0) (q : ℍ) :
    cutoffKernelJet s δ q 0=badKernel s δ q := by
  funext v;exact cutoffKernelJet_zero_eq hs hδ q v

lemma badKernel_response4_tail {s δ : ℝ} (hs : 1≤s) (hδ : 1≤s*δ) (q : ℍ) (hq : ‖q‖≤1)
    (a b c d : Frame) :
    (∫v : SU2,|outputWord [a,b,c,d] (badKernel s δ q) v|)≤
      1088000000*s^2*Real.exp (8-s*δ/2) := by
  have hs0 : 0<s := by linarith only [hs]
  have hδ0 : 0<δ := (mul_pos_iff_of_pos_left hs0).mp (by linarith only [hδ])
  rw [←cutoffKernelJet_eq_badKernel hs0.ne' hδ0.ne']
  exact cutoff_response4_tail hs hδ q hq a b c d

/-- Constants precede volume, any actual current prior and all four unit frames. -/
theorem actual_prior_badKernel_response4_tail {β₀ β p : ℝ}
    (hβ₀ : 1≤β₀) (hwindow : β₀/2≤β) (hβ : β≤β₀) (hp : 2≤p^2) (n : ℕ)
    (μ : Measure (Field (doubleIndex n))) [IsProbabilityMeasure μ]
    (l : Link 4 n) (a b c d : Frame) :
    (∫U,(∫v : SU2,|outputWord [a,b,c,d] (badKernel (4*β₀) (p^2/(8*β)) (mean U l)) v|) ∂μ)≤
      69632000000*β^2*Real.exp (8-p^2/4) := by
  have hb : 0<β := by linarith only [hβ₀,hwindow]
  have hs0 : 0<4*β₀ := by linarith only [hβ₀]
  have hδ0 : 0<p^2/(8*β) := div_pos (by linarith only [hp]) (by positivity)
  simp_rw [←cutoffKernelJet_eq_badKernel hs0.ne' hδ0.ne']
  exact actual_prior_thermal_cutoff_response4_tail hβ₀ hwindow hβ hp n μ l a b c d

lemma continuous_badScalarJet_joint (b : ℝ) (k : ℕ) (hk : k≤4) :
    Continuous (fun z : ℝ×ℝ=>badScalarJet b z.1 k z.2) := by
  cases k with
  | zero =>
    exact continuous_const.sub ((PolynomialCutoff.continuous_jet 0 (by omega)).comp
      (continuous_fst.add (continuous_const.mul continuous_snd)))
  | succ k =>
    exact continuous_const.mul ((PolynomialCutoff.continuous_jet (k+1) hk).comp
      (continuous_fst.add (continuous_const.mul continuous_snd)))

lemma continuous_weightedScalarJet_joint (b : ℝ) (k : ℕ) (hk : k≤4) :
    Continuous (fun z : ℝ×ℝ=>weightedScalarJet b z.1 k z.2) := by
  apply (Real.continuous_exp.comp continuous_snd).mul
  apply continuous_finsetSum
  intro i hi
  exact continuous_const.mul (continuous_badScalarJet_joint b i (by have := mem_range.mp hi;omega))

lemma continuous_cutoffKernelJet_joint (s δ : ℝ) (k : ℕ) (hk : k≤4) :
    Continuous (fun z : ℍ×SU2=>cutoffKernelJet s δ z.1 k z.2) := by
  apply Continuous.div
  · have hc : Continuous (fun z : ℍ×SU2 => (‖z.1‖/δ-1,mark s 1 z.1 z.2)) := by
      unfold mark pairing
      fun_prop
    have h := (continuous_weightedScalarJet_joint (-(s*δ)⁻¹) k hk).comp hc
    exact h
  · have h := continuous_Z.comp (show Continuous (fun z : ℍ × SU2 => (s, z.1)) from
      continuous_const.prodMk continuous_fst)
    exact h
  · intro z;exact (Z_pos s z.1).ne'

lemma continuous_cutoff_response4_joint (s δ : ℝ) (a b c d : Frame) :
    Continuous (fun z : ℍ×SU2=>outputWord [a,b,c,d] (cutoffKernelJet s δ z.1 0) z.2) := by
  have h1:=continuous_cutoffKernelJet_joint s δ 1 (by omega)
  have h2:=continuous_cutoffKernelJet_joint s δ 2 (by omega)
  have h3:=continuous_cutoffKernelJet_joint s δ 3 (by omega)
  have h4:=continuous_cutoffKernelJet_joint s δ 4 (by omega)
  simp_rw [outputWord_four s _ (cutoffKernelJet s δ _) (hasDerivAt_cutoffKernelJet s δ _)]
  have hm (u : SU2) : Continuous (fun z : ℍ×SU2=>mark s u z.1 z.2) := by unfold mark pairing;fun_prop
  fun_prop

lemma continuous_badKernel_response4_joint {s δ : ℝ} (hs : s≠0) (hδ : δ≠0) (a b c d : Frame) :
    Continuous (fun z : ℍ×SU2=>outputWord [a,b,c,d] (badKernel s δ z.1) z.2) := by
  simp_rw [←cutoffKernelJet_eq_badKernel hs hδ]
  exact continuous_cutoff_response4_joint s δ a b c d

private lemma integrable_prior_continuous {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (μ : Measure X) [IsFiniteMeasure μ] (Q : C(X,ℍ)) (A : C(X,ℝ))
    (F : ℍ×SU2 → ℝ) (hF : Continuous F) :
    Integrable (fun z : X×SU2=>A z.1*F (Q z.1,z.2)) (μ.prod volume) := by
  have hc := (A.continuous.comp (continuous_fst : Continuous (fun z : X×SU2=>z.1))).mul
    (hF.comp ((Q.continuous.comp continuous_fst).prodMk continuous_snd))
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma integrable_prior_badKernel_response4 {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (μ : Measure X) [IsFiniteMeasure μ] {s δ : ℝ} (hs : s≠0) (hδ : δ≠0)
    (Q : C(X,ℍ)) (A : C(X,ℝ)) (a b c d : Frame) :
    Integrable (fun z : X×SU2=>A z.1*outputWord [a,b,c,d] (badKernel s δ (Q z.1)) z.2) (μ.prod volume) := by
  exact integrable_prior_continuous μ Q A _ (continuous_badKernel_response4_joint hs hδ a b c d)

lemma actual_badKernel_eq_rho_of_chord {n : ℕ} (s : ℝ) (V : Field n) (U : Field (doubleIndex n))
    (l : Link 4 n) {θ : ℝ} (hθ : 0<θ) (hM : (1/2:ℝ)≤‖mean U l‖)
    (hK : θ≤WilsonAveragedSmallLarge.kernelChord V U l) :
    badKernel s (θ^2/8) (mean U l) (V l)=rho s (mean U l) (V l) := by
  apply badKernel_eq_rho (by positivity)
  have hh:=WilsonAveragedSmallLarge.softGap_ge_of_kernelChord V U l hθ.le hM hK
  change θ^2/4≤‖mean U l‖-pairing (V l) (mean U l) at hh
  linarith only [hh]

/-- Both endpoint gauge transformations preserve the cutoff and its exact normalizer. -/
lemma badKernel_frame (s δ : ℝ) (a b v : SU2) (q : ℍ) :
    badKernel s δ (frame a b q) (a*v*b⁻¹)=badKernel s δ q v := by
  simp only [badKernel,rho_frame,pairing_frame,(frame a b).norm_map]

lemma response4_test_tail {s δ : ℝ} (hs : 1≤s) (q : ℍ) (hq : ‖q‖≤1)
    (a b c d : Frame) (χ : C(SU2,ℝ)) (hχ : ∀v,0≤χ v ∧ χ v≤1)
    (hsupp : ∀v,χ v≠0→δ≤‖q‖-pairing v q) :
    (∫v : SU2,χ v*|response4 s q a b c d v|)≤34*s^2*Real.exp (8-s*δ/2) := by
  have hs0 : 0≤s := le_trans (by norm_num) hs
  have he (v : SU2) : χ v≤Real.exp (-s*δ/2)*Real.exp (s*(‖q‖-pairing v q)/2) := by
    rw [←Real.exp_add]
    by_cases hz : χ v=0
    · rw [hz];exact (Real.exp_pos _).le
    · apply (hχ v).2.trans
      apply Real.one_le_exp_iff.mpr
      have hh:=mul_le_mul_of_nonneg_left (hsupp v hz) hs0
      linarith only [hh]
  have hR : Continuous (fun v : SU2 => |response4 s q a b c d v|) :=
    ((continuous_response4 s a b c d).comp (continuous_const.prodMk continuous_id)).abs
  have hW : Continuous (fun v : SU2 => Real.exp (s*(‖q‖-pairing v q)/2)) := by fun_prop
  have hi:=integral_weighted_test_bound _ _ _ _ _ hR hW χ.continuous
    (fun v=>abs_nonneg _) (Real.exp_pos _).le he (response4_exponential_moment hs q hq a b c d)
  apply hi.trans_eq
  rw [Real.exp_sub]
  rw [show -s*δ/2= -(s*δ/2) by ring,Real.exp_neg]
  ring

section ActualPrior
variable {X : Type} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]

/-- Signed input mass is retained without normalizing a restriction. -/
lemma prior_response4_test_tail {s δ : ℝ} (hs : 1≤s) (Q : C(X,ℍ))
    (hQ : ∀x,‖Q x‖≤1) (a b c d : Frame) (A : C(X,ℝ))
    (χ : C(X×SU2,ℝ)) (hχ : ∀x v,0≤χ (x,v) ∧ χ (x,v)≤1)
    (hsupp : ∀x v,χ (x,v)≠0→δ≤‖Q x‖-pairing v (Q x)) :
    (∫x,(∫v : SU2,|A x| *χ (x,v)*|response4 s (Q x) a b c d v|) ∂μ)≤
      (34*s^2*Real.exp (8-s*δ/2))*(∫x,|A x| ∂μ) := by
  have hi (x : X) : (∫v : SU2,χ (x,v)*|response4 s (Q x) a b c d v|)≤
      34*s^2*Real.exp (8-s*δ/2) :=
    response4_test_tail hs (Q x) (hQ x) a b c d
      ⟨fun v=>χ (x,v),χ.continuous.comp (continuous_const.prodMk continuous_id)⟩
      (hχ x) (hsupp x)
  simp_rw [mul_assoc,integral_const_mul]
  calc
    _≤∫x,|A x| *(34*s^2*Real.exp (8-s*δ/2)) ∂μ := by
      apply integral_mono_of_nonneg
      · exact ae_of_all _ (fun x=>mul_nonneg (abs_nonneg _) (integral_nonneg
          (fun v=>mul_nonneg (hχ x v).1 (abs_nonneg _))))
      · exact (A.continuous.abs.mul continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      · exact ae_of_all _ (fun x=>mul_le_mul_of_nonneg_left (hi x) (abs_nonneg _))
    _=_ := by rw [integral_mul_const];ring

end ActualPrior

open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonAveragedBlock SU2WilsonAveragedPaths

lemma actual_prior_thermal_response4_tail {β₀ β p : ℝ}
    (hβ₀ : 1≤β₀) (hwindow : β₀/2≤β) (hβ : β≤β₀) (n : ℕ)
    (μ : Measure (Field (doubleIndex n))) [IsProbabilityMeasure μ]
    (l : Link 4 n) (a b c d : Frame) (χ : C(Field (doubleIndex n)×SU2,ℝ))
    (hχ : ∀U v,0≤χ (U,v) ∧ χ (U,v)≤1)
    (hsupp : ∀U v,χ (U,v)≠0→p^2/(4*β)≤‖mean U l‖-pairing v (mean U l)) :
    (∫U,(∫v : SU2,χ (U,v)*|response4 (4*β₀) (mean U l) a b c d v|) ∂μ)≤
      2176*β^2*Real.exp (8-p^2/2) := by
  have hb : 0<β := by linarith only [hβ₀,hwindow]
  have hs : 1≤4*β₀ := by linarith only [hβ₀]
  have hh:=prior_response4_test_tail μ hs
    ⟨fun U=>mean U l,continuous_mean l⟩ (fun U=>norm_mean_le U l) a b c d 1 χ hχ hsupp
  simp only [ContinuousMap.one_apply,abs_one,one_mul,integral_const,probReal_univ,smul_eq_mul,mul_one,
    ContinuousMap.coe_mk] at hh
  apply hh.trans
  have hcoef : 34*(4*β₀)^2≤2176*β^2 := by
    nlinarith only [sq_le_sq₀ (by linarith only [hβ₀] : 0≤4*β₀)
      (by positivity : 0≤8*β) |>.mpr (by linarith only [hwindow] : 4*β₀≤8*β)]
  have hcost : p^2/2≤(4*β₀)*(p^2/(4*β))/2 := by
    have hm:=mul_le_mul_of_nonneg_right hβ (sq_nonneg p)
    apply (le_div_iff₀ (by positivity : (0:ℝ)<2)).mpr
    rw [show (4*β₀)*(p^2/(4*β))=β₀*p^2/β by field_simp]
    apply (le_div_iff₀ hb).mpr
    nlinarith only [hm]
  exact mul_le_mul hcoef (Real.exp_le_exp.mpr (by linarith only [hcost]))
    (Real.exp_pos _).le (by positivity)

/-- Thermal normalization absorbs the complete fourth-response cost at a fixed threshold. -/
theorem actual_prior_badKernel_thermal_small {β₀ β p : ℝ}
    (hβ₀ : 1≤β₀) (hwindow : β₀/2≤β) (hβ : β≤β₀) (hp : 512≤p^2) (n : ℕ)
    (μ : Measure (Field (doubleIndex n))) [IsProbabilityMeasure μ]
    (l : Link 4 n) (a b c d : Frame) :
    (∫U,(∫v : SU2,|outputWord [a,b,c,d] (badKernel (4*β₀) (p^2/(8*β)) (mean U l)) v|) ∂μ)≤
      β^2*Real.exp (-p^2/8) := by
  have hh:=actual_prior_badKernel_response4_tail hβ₀ hwindow hβ (by linarith only [hp]) n μ l a b c d
  have htwo : (2:ℝ)≤Real.exp 1 := by linarith only [Real.add_one_le_exp (1:ℝ)]
  have hC : (69632000000:ℝ)≤Real.exp 56 := by
    calc
      _≤(2:ℝ)^56 := by norm_num
      _≤(Real.exp 1)^56 := pow_le_pow_left₀ (by norm_num) htwo 56
      _=Real.exp 56 := by rw [←Real.exp_nat_mul];norm_num
  have hsmall : 69632000000*Real.exp (8-p^2/4)≤Real.exp (-p^2/8) := by
    calc
      _≤Real.exp 56*Real.exp (8-p^2/4) := mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le
      _=Real.exp (64-p^2/4) := by rw [←Real.exp_add];congr 1;ring
      _≤Real.exp (-p^2/8) := Real.exp_le_exp.mpr (by linarith only [hp])
  calc
    _≤69632000000*β^2*Real.exp (8-p^2/4) := hh
    _=β^2*(69632000000*Real.exp (8-p^2/4)) := by ring
    _≤β^2*Real.exp (-p^2/8) := mul_le_mul_of_nonneg_left hsmall (sq_nonneg β)

end Mettapedia.QuantumTheory.YangMills.WilsonKernelBirthResponse
