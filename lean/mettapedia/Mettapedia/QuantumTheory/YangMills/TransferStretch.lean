import Mettapedia.QuantumTheory.YangMills.TransferDefect
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Small changes of period in the thermal trace test

The reciprocal purity excess on a short cylinder increases at most
linearly when a transverse period grows. In the time direction there
is a compensating loss from raising every excited weight to a power
slightly greater than one. The estimates below use the *same* original
spectrum at the two periods in each comparison. The transverse bound
on the numerator allows the use of a different transfer direction.
-/

noncomputable section
set_option autoImplicit false

open Real Filter Topology

namespace Mettapedia.QuantumTheory.YangMills.TransferDefect

namespace Stretch

variable {d x r : ℝ}

private theorem exp_bounds : 301/10000 ≤ exp (-(7/2)) ∧ exp (-(7/2)) ≤ 303/10000 := by
  rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _),
    inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  have he : exp (7/2) ^ 2 = exp 1 ^ 7 := by
    rw [sq, ← exp_add, ← Real.exp_nat_mul]
    norm_num
  have ha := pow_le_pow_left₀ (by positivity) Real.exp_one_lt_d9.le 7
  have hb := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 7
  constructor
  · apply le_of_sq_le_sq _ (by norm_num)
    rw [he]
    exact ha.trans (by norm_num)
  · apply le_of_sq_le_sq _ (exp_pos _).le
    rw [he]
    exact le_trans (by norm_num) hb

private theorem shrink (hd : 0 < d) (hd' : d ≤ 1/10000)
    (hx : 0 ≤ x) (hx' : x ≤ 301/10000) :
    x ^ (1+d) ≤ (1-3498/1000*d)*x := by
  rcases hx.eq_or_lt with he|hp
  · rw [← he, zero_rpow (by positivity : 1 + d ≠ 0), mul_zero]
  rw [rpow_add hp,Real.rpow_one,mul_comm]
  apply mul_le_mul_of_nonneg_right _ hx
  refine (rpow_le_rpow hx (hx'.trans exp_bounds.1) hd.le).trans ?_
  rw [rpow_def_of_pos (exp_pos _),Real.log_exp,neg_mul,exp_neg]
  refine (inv_le_comm₀ (exp_pos _) (by linarith)).mpr ?_
  refine le_trans ?_ (Real.add_one_le_exp _)
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  nlinarith only [hd, mul_le_mul_of_nonneg_left hd' hd.le]

private theorem square_loss (hd : 0 < d) (hx : 0 ≤ x) (hx' : x ≤ 301/10000) :
    x^2 - (x ^ (1+d))^2 ≤ 212/1000*d*x := by
  rcases hx.eq_or_lt with he|hp
  · rw [← he, zero_rpow (by positivity : 1 + d ≠ 0)]
    norm_num
  have hh := log_le_sub_one_of_pos (show 0 < exp (-(7/2)) / x by positivity)
  rw [log_div (exp_pos _).ne' hp.ne',log_exp] at hh
  have ht := mul_le_mul_of_nonneg_right hh hx
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ hp.ne'] at ht
  have hu : -x * log x ≤ 106/1000 := by linarith only [ht,hx',exp_bounds.2]
  rw [rpow_add hp,rpow_one,mul_pow, rpow_def_of_pos hp, sq (Real.exp _), ← exp_add]
  have hv := mul_le_mul_of_nonneg_left (Real.add_one_le_exp
    (log x*d + log x*d)) (sq_nonneg x)
  linarith only [hv,mul_le_mul_of_nonneg_right hu (mul_nonneg hd.le hx)]

private theorem tiny_power (hd : 0 < d) (hd' : d ≤ 1/10000)
    (hr : 0 ≤ r) (hr' : r ≤ 301/10000) :
    ((1+r) ^ d)^2 ≤ 1 + 2*d*r*(1-48/100*r) := by
  have hp : 0 < 1+r := by linarith
  have hl : 0 ≤ log (1+r) := log_nonneg (by linarith)
  have he := quadratic_le_exp_of_nonneg hl
  rw [exp_log hp] at he
  have ht : log (1+r) ≤ r - 481/1000*r^2 := by
    by_cases h : log (1+r) ≤ 981/1000*r
    · nlinarith only [h,hr,mul_le_mul_of_nonneg_right hr' hr]
    · linarith only [he,pow_le_pow_left₀ (by positivity) (le_of_not_ge h) 2,sq_nonneg r]
  rw [rpow_def_of_pos hp,sq (exp _),← exp_add]
  have hv : log (1+r)*d+log (1+r)*d ≤ 2*r*d := by
    linarith only [mul_le_mul_of_nonneg_right (show log (1+r) ≤ r by
      linarith only [ht,sq_nonneg r]) hd.le]
  have hk : log (1+r)*d+log (1+r)*d < 1 := by
    nlinarith only [hv, mul_le_mul_of_nonneg_left hr' hd.le,hd']
  refine (exp_bound_div_one_sub_of_interval (by positivity) hk).trans ?_
  rw [div_le_iff₀ (by linarith)]
  have ha := mul_le_mul_of_nonneg_right hv
    (show 0 ≤ 2*d*r*(1-48/100*r) from mul_nonneg (by positivity) (by linarith))
  have hb := mul_le_mul_of_nonneg_right hd' (show 0 ≤ d*r^2 by positivity)
  linarith only [ha,hb,mul_le_mul_of_nonneg_left ht hd.le,
    show 0 ≤ d*r^2 by positivity, show 0 ≤ d^2*r^3 by positivity]

/-- Weights of the excited states relative to a leading weight at the
short time. The sums of the same powers after stretching are s and S. -/
structure Tail (d r R s S : ℝ) : Prop where
  pos : 0 ≤ r
  sq_nonneg' : 0 ≤ R
  pos' : 0 ≤ s
  sq' : 0 ≤ S
  top : R ≤ r
  total : R ≤ r^2
  powers : r ≤ 301/10000 →
    s ≤ (1-3498/1000*d)*r ∧
    (1-3498/1000*d)^2*R-S ≤ 2*r*((1-3498/1000*d)*r-s) ∧
    R-S ≤ 212/1000*d*r

variable {R s S : ℝ}

theorem Tail.of_hasSum {ι : Type*} {w : ι → ℝ} (hd : 0 < d) (hd' : d ≤ 1/10000)
    (hw : ∀ i, w i ∈ Set.Icc (0:ℝ) 1) (hr : HasSum w r)
    (hR : HasSum (fun i => (w i)^2) R)
    (hs : HasSum (fun i => w i ^ (1+d)) s)
    (hS : HasSum (fun i => (w i ^ (1+d))^2) S) :
    Tail d r R s S := by
  have hw' (i) := (hr.summable.le_tsum i (fun j _ => (hw j).1)).trans_eq hr.tsum_eq
  refine ⟨hr.nonneg (fun i => (hw i).1),hR.nonneg (fun _ => sq_nonneg _),
    hs.nonneg (fun i => rpow_nonneg (hw i).1 _),hS.nonneg (fun _ => sq_nonneg _),
    hasSum_le (fun i => pow_le_of_le_one (hw i).1 (hw i).2 (by decide)) hR hr,?_,?_⟩
  · rw [sq]
    exact hasSum_le (fun i => by
      rw [sq]; exact mul_le_mul_of_nonneg_right (hw' i) (hw i).1) hR (hr.mul_left r)
  intro h
  let c := 1-3498/1000*d
  have hsh (i) : w i ^ (1+d) ≤ c*w i :=
    shrink hd hd' (hw i).1 ((hw' i).trans h)
  refine ⟨hasSum_le hsh hs (hr.mul_left c),?_,
    hasSum_le (fun i => square_loss hd (hw i).1 ((hw' i).trans h))
      (hR.sub hS) (hr.mul_left _)⟩
  refine hasSum_le (fun i => ?_) ((hR.mul_left (c^2)).sub hS)
    (((hr.mul_left c).sub hs).mul_left (2*r))
  change c^2*w i^2 - (w i ^ (1+d))^2 ≤ 2*r*(c*w i-w i ^ (1+d))
  rw [← mul_pow, sq_sub_sq]
  have hc : c*w i ≤ w i := mul_le_of_le_one_left (hw i).1 (by unfold c; linarith)
  exact mul_le_mul_of_nonneg_right (by linarith only [hsh i, hc, hw' i]) (sub_nonneg.mpr (hsh i))

/-- The purity excess evaluated on relative weights. -/
def ratio (r R : ℝ) := (1+r)^2/(1+R)-1

theorem Tail.small (h : Tail d r R s S) (hmax : ratio r R ≤ 601/10000) :
    r ≤ 301/10000 := by
  have hr := h.pos
  have hR := h.sq_nonneg'
  rw [ratio,sub_le_iff_le_add,div_le_iff₀ (by positivity)] at hmax
  have ha : r ≤ 601/10000 := by
    by_contra!
    nlinarith only [hmax,h.top,show 601/10000 < r by assumption,hr]
  have ht : 2*r ≤ 601/10000*(1+r^2) := by linarith only [hmax,h.total]
  by_contra! hh
  linarith only [ht,hh, mul_nonneg (sub_nonneg.mpr ha)
    (sub_nonneg.mpr hh.le)]

theorem Tail.identity (h : Tail d r R s S) :
    (1+R) * ratio r R = 2*r + r^2 - R := by
  have hp := h.sq_nonneg'
  unfold ratio
  rw [mul_sub,mul_div_cancel₀ _ (by positivity : 1+R ≠ 0)]
  ring

theorem Tail.nonneg (h : Tail d r R s S) : 0 ≤ ratio r R := by
  have hR := h.sq_nonneg'
  exact nonneg_of_mul_nonneg_right (by rw [h.identity]; linarith only [h.pos,h.total])
    (show 0 < 1+R by positivity)

theorem Tail.time (h : Tail d r R s S) (hd : 0 < d) (hd' : d ≤ 1/10000)
    (hmax : ratio r R ≤ 601/10000) :
    ratio s S ≤ (1-349/100*d)*ratio r R := by
  let c := 1-3498/1000*d
  let t := 1-349/100*d
  let q := ratio r R
  have hc : 0 ≤ c := by unfold c; linarith
  have hc' : c ≤ 1 := by unfold c; linarith
  have ht : 0 ≤ t := by unfold t; linarith
  have ht' : t ≤ 1 := by unfold t; linarith
  have hq : 0 ≤ q := h.nonneg
  have hr := h.small hmax
  have hr0 := h.pos
  have hR := h.sq_nonneg'
  have hs := h.pos'
  have hS := h.sq'
  have hm := h.powers hr
  have hs' : s ≤ c*r := hm.1
  have he : c^2*R-S ≤ 2*r*(c*r-s) := hm.2.1
  have hR' : R ≤ 1/1000 := by
    linarith only [h.total, pow_le_pow_left₀ hr0 hr 2]
  have hct : c*(1-t*c) ≤ 7*d := by
    have hh : 0 ≤ 1-t*c := sub_nonneg.mpr (mul_le_one₀ ht' hc hc')
    apply (mul_le_of_le_one_left hh hc').trans
    unfold c t
    nlinarith only [hd,sq_nonneg d]
  have h1 : c*(1+R) ≤ t*(1+c^2*R) := by
    have hh : c-t = -(8/1000)*d := by unfold c t; ring
    linarith only [hd,hh,mul_le_mul_of_nonneg_right hct hR,
      mul_le_mul_of_nonneg_left hR' hd.le]
  have h2 : (1+c*r)^2 ≤ (1+t*q)*(1+c^2*R) := by
    have heq : (1+R)*q = 2*r+r^2-R := h.identity
    linarith only [congrArg (c * ·) heq, mul_le_mul_of_nonneg_right h1 hq,
      mul_nonneg (sub_nonneg.mpr (pow_le_of_le_one hc hc' (by decide : 2 ≠ 0)))
        (sub_nonneg.mpr h.total)]
  have hx : (1+t*q)*(2*r) ≤ 2 := by
    have hu : t*q ≤ 601/10000 := (mul_le_of_le_one_left hq ht').trans hmax
    nlinarith only [mul_le_mul_of_nonneg_right hu hr0,hr]
  rw [ratio,sub_le_iff_le_add,div_le_iff₀ (by positivity)]
  change (1+s)^2 ≤ (t*q+1)*(1+S)
  linarith only [h2, mul_le_mul_of_nonneg_left he (show 0 ≤ 1+t*q by positivity),
    mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr hs'),pow_le_pow_left₀ hs hs' 2]

theorem Tail.transverse (h : Tail d r R s S) (hd : 0 < d) (hd' : d ≤ 1/10000)
    (hmax : ratio r R ≤ 601/10000) :
    ((1+r) ^ (1+d))^2 / (1+S)-1 ≤ (1+116/100*d)*ratio r R := by
  let q := ratio r R
  have hq : 0 ≤ q := h.nonneg
  have hR := h.sq_nonneg'
  have hS := h.sq'
  have hr0 := h.pos
  have hr := h.small hmax
  have hu : (1+r)^2 = (1+q)*(1+R) := by
    have hh : (1+R)*q = 2*r + r^2 - R := h.identity
    linarith only [hh]
  have hw : (1+r)^2 ≤ (1+q)*(1+S)*(1+212/1000*d*r) := by
    rw [hu,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [(h.powers hr).2.2,show 0 ≤ d*r*S by positivity]
  have hm : (1+212/1000*d*r)*((1+r)^d)^2 ≤ 1+2*d*r*(1107/1000-48/100*r) := by
    apply (mul_le_mul_of_nonneg_left (tiny_power hd hd' hr0 hr)
      (by positivity : 0 ≤ 1+212/1000*d*r)).trans
    have ht : 212/1000*d*r ≤ 1/1000 := by
      linarith only [mul_le_mul hd' hr hr0 (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_right ht (show 0 ≤ d*r by positivity),
      show 0 ≤ d^2*r^3 by positivity]
  have hqq : 2*r*(1+q) ≤ q*(1+r)^2 := by
    have hh : (1+R)*q = 2*r + r^2 - R := h.identity
    linarith only [hh,h.total,mul_le_mul_of_nonneg_left h.total hq]
  have hp : (1+r)^2*(1107/1000-48/100*r) ≤ 116/100 := by
    linarith only [hr,pow_le_pow_left₀ hr0 hr 2,show 0 ≤ r^3 by positivity]
  have ht : (1+q)*(1+2*d*r*(1107/1000-48/100*r)) ≤ 1+(1+116/100*d)*q := by
    linarith only [mul_le_mul_of_nonneg_right hqq
      (mul_nonneg hd.le (show 0 ≤ 1107/1000-48/100*r by linarith)),
      mul_le_mul_of_nonneg_left hp (mul_nonneg hd.le hq)]
  rw [rpow_add (by positivity : 0 < 1+r),rpow_one,mul_pow,sub_le_iff_le_add,
    div_le_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_right hw (sq_nonneg _)).trans
  change _ ≤ ((1+116/100*d)*q + 1)*(1+S)
  rw [mul_assoc ((1+q)*(1+S))]
  apply (mul_le_mul_of_nonneg_left hm (by positivity)).trans
  linarith only [mul_le_mul_of_nonneg_right ht (show 0 ≤ 1+S by positivity)]

/-- Four traces at times t, 2t, (1+d)t and 2(1+d)t, after separating
one leading eigenvalue. -/
def Powers (d A B C D : ℝ) : Prop :=
  ∃ a r R s S : ℝ, 0 < a ∧ Tail d r R s S ∧ A = a*(1+r) ∧ B = a^2*(1+R) ∧
    C = a^(1+d)*(1+s) ∧ D = (a^(1+d))^2*(1+S)

variable {ι : Type*} {A B C D E : ℝ} {w : ι → ℝ}

private theorem leading (hA : HasSum w A) (ha : 0 < A) :
    ∃ i, 0 < w i ∧ ∀ j, w j ≤ w i := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, 0 < w i := by
    by_contra! h
    have hh := hasSum_le h hA (show HasSum (fun _ : ι => (0:ℝ)) 0 from hasSum_zero)
    exact ha.not_ge hh
  have hf : {j | w i ≤ w j}.Finite := by
    have h := hA.summable.tendsto_cofinite_zero.eventually (gt_mem_nhds hi)
    simpa [Filter.eventually_cofinite] using h
  obtain ⟨a,ha,hm⟩ := hf.exists_maximalFor w _ ⟨i,show w i ≤ w i from le_rfl⟩
  have hi' : w i ≤ w a := ha
  refine ⟨a,hi.trans_le hi',fun j => ?_⟩
  by_contra! hj
  exact hj.not_ge (hm (show j ∈ {j | w i ≤ w j} from hi'.trans hj.le) hj.le)

private theorem separate {f : ι → ℝ} (h : HasSum f A) (i : ι)
    [DecidableEq ι] (g : ι → ℝ) (hz : g i = 0)
    (hj : ∀ j, j ≠ i → g j = f j / f i) :
    HasSum g ((A-f i)/f i) := by
  convert! ((h.sub (hasSum_ite_eq i (f i))).div_const (f i)) using 1
  funext j
  by_cases hh : j = i
  · subst j; simp [hz]
  · simp [hj j hh,hh]

theorem Powers.of_hasSum (hd : 0 < d) (hd' : d ≤ 1/10000) (hw : ∀ i, 0 ≤ w i)
    (hA : HasSum w A) (ha : 0 < A)
    (hB : HasSum (fun i => (w i)^2) B)
    (hC : HasSum (fun i => w i ^ (1+d)) C)
    (hD : HasSum (fun i => (w i ^ (1+d))^2) D) :
    Powers d A B C D := by
  classical
  obtain ⟨i,hi,hu⟩ := leading hA ha
  let v : ι → ℝ := fun j => if j = i then 0 else w j / w i
  have hv : ∀ j, v j ∈ Set.Icc (0:ℝ) 1 := by
    intro j
    unfold v
    split
    · exact ⟨le_rfl,zero_le_one⟩
    · exact ⟨div_nonneg (hw j) hi.le,(div_le_one hi).mpr (hu j)⟩
  have hz : v i = 0 := by simp [v]
  have hj (j) (h : j ≠ i) : v j = w j / w i := ite_eq_right h
  have hr := separate hA i v hz hj
  have hR := separate hB i (fun j => v j^2) (by simp [hz])
    (fun j h => by rw [hj _ h,div_pow])
  have hs := separate hC i (fun j => v j ^ (1+d))
    (by rw [hz, zero_rpow (by positivity : 1+d ≠ 0)])
    (fun j h => by rw [hj _ h,div_rpow (hw j) hi.le])
  have hS := separate hD i (fun j => (v j ^ (1+d))^2)
    (by rw [hz, zero_rpow (by positivity : 1+d ≠ 0)]; norm_num)
    (fun j h => by rw [hj _ h,div_rpow (hw j) hi.le,div_pow])
  refine ⟨w i,_,_,_,_,hi,Tail.of_hasSum hd hd' hv hr hR hs hS,?_⟩
  have eq (z a : ℝ) (hp : 0 < a) : z = a*(1+(z-a)/a) := by field_simp; ring
  exact ⟨eq _ _ hi,eq _ _ (by positivity),eq _ _ (by positivity),eq _ _ (by positivity)⟩

private theorem scaled {a : ℝ} (ha : 0 < a) (r R : ℝ) :
    excess (a*(1+r)) (a^2*(1+R)) = ratio r R := by
  rw [excess,ratio,mul_pow, mul_div_mul_left _ _ (by positivity : a^2 ≠ 0)]

theorem Powers.time (h : Powers d A B C D) (hd : 0 < d) (hd' : d ≤ 1/10000)
    (hmax : excess A B ≤ 601/10000) :
    excess C D ≤ (1-349/100*d)*excess A B := by
  obtain ⟨a,r,R,s,S,ha,ht,rfl,rfl,rfl,rfl⟩ := h
  rw [scaled ha] at hmax
  rw [scaled ha,scaled (rpow_pos_of_pos ha _)]
  exact ht.time hd hd' hmax

theorem Powers.transverse (h : Powers d A B C D) (hd : 0 < d) (hd' : d ≤ 1/10000)
    (hE : 0 ≤ E) (he : E ≤ A ^ (1+d))
    (hmax : excess A B ≤ 601/10000) :
    excess E D ≤ (1+116/100*d)*excess A B := by
  obtain ⟨a,r,R,s,S,ha,ht,rfl,rfl,rfl,rfl⟩ := h
  rw [scaled ha] at hmax ⊢
  have hr := ht.pos
  have hS := ht.sq'
  rw [mul_rpow ha.le (by positivity : 0 ≤ 1+r)] at he
  refine le_trans ?_ (ht.transverse hd hd' hmax)
  unfold excess
  have hh : E^2/((a^(1+d))^2*(1+S)) ≤
      (a^(1+d)*((1+r)^(1+d)))^2/((a^(1+d))^2*(1+S)) := by gcongr
  rw [mul_pow,mul_div_mul_left _ _ (by positivity : (a^(1+d))^2 ≠ 0)] at hh
  linarith only [hh]

theorem power_le (hd : 0 < d) (hw : ∀ i, 0 ≤ w i) (hA : HasSum w A)
    (ha : 0 < A) (hC : HasSum (fun i => w i ^ (1+d)) C) :
    C ≤ A ^ (1+d) := by
  rw [rpow_add ha,rpow_one]
  refine hasSum_le (fun i => ?_) hC (hA.mul_right (A^d))
  have hi := (hA.summable.le_tsum i (fun j _ => hw j)).trans_eq hA.tsum_eq
  rcases (hw i).eq_or_lt with he|hp
  · rw [← he,zero_rpow (by positivity : 1+d ≠ 0),zero_mul]
  rw [rpow_add hp,rpow_one]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow hp.le hi hd.le) hp.le

theorem Powers.nonneg (h : Powers d A B C D) : 0 ≤ excess A B := by
  obtain ⟨a,r,R,s,S,ha,ht,rfl,rfl,rfl,rfl⟩ := h
  rw [scaled ha]
  exact ht.nonneg

private theorem combine (hd : 0 < d) :
    (1-349/100*d)*(1+116/100*d)^3 ≤ 1-d/100 := by
  linarith only [sq_nonneg d, show 0 ≤ d^3 by positivity, show 0 ≤ d^4 by positivity]

/-- At corner i the rectangle has i stretched periods. A uses half of
one remaining unstretched period, B the whole period. In the first
three comparisons the halved period changes to another equal period.
At the last corner stretch the halved period itself. -/
theorem cylinder (A B C : ℕ → ℝ) (hd : 0 < d) (hd' : d ≤ 1/10000)
    (law : ∀ i < 4, Powers d (A i) (B i) (C i) (B (i+1)))
    (space : ∀ i < 3, 0 ≤ A (i+1) ∧ A (i+1) ≤ (A i)^(1+d))
    (hmax : excess (A 0) (B 0) ≤ 6/100) :
    excess (C 3) (B 4) ≤ (1-d/100)*excess (A 0) (B 0) := by
  let k := 1+116/100*d
  have hk : 1 ≤ k := by unfold k; linarith
  have hu : k ≤ 1+116/100*(1/10000) := by unfold k; linarith
  have ht (i : ℕ) (hi : i ≤ 3) :
      k^i*excess (A 0) (B 0) ≤ 601/10000 := by
    have hh := pow_le_pow_right₀ hk hi
    have hm := hh.trans (pow_le_pow_left₀ (by linarith) hu 3)
    exact (mul_le_mul hm hmax (law 0 (by decide)).nonneg (by norm_num)).trans (by norm_num)
  have he (i : ℕ) (hi : i ≤ 3) :
      excess (A i) (B i) ≤ k^i*excess (A 0) (B 0) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hh := ih (Nat.le_of_succ_le hi)
      have hs := space i hi
      rw [pow_succ', mul_assoc]
      exact ((law i (by omega)).transverse hd hd' hs.1 hs.2
        (hh.trans (ht i (by omega)))).trans (mul_le_mul_of_nonneg_left hh (by linarith))
  have h3 := he 3 le_rfl
  refine ((law 3 (by decide)).time hd hd' (h3.trans (ht 3 le_rfl))).trans ?_
  apply (mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ 1-349/100*d)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (combine hd) (law 0 (by decide)).nonneg

/-- A monotone quantity for variable stretches. The step size can tend
to zero, for example if the period is increased by four mesh steps. -/
theorem iterate {n : ℕ} (a q : ℕ → ℝ) (ha : ∀ i, 0 < a i) (hq : ∀ i, 0 ≤ q i)
    (step : ∀ i < n, q i ≤ 6/100 → ∃ d : ℝ, 0 < d ∧ d ≤ 1/10000 ∧
        a (i+1) = a i*(1+d) ∧ q (i+1) ≤ (1-d/100)*q i)
    (h : q 0 ≤ 6/100) : q n ≤ 6/100 ∧ a n * q n ^ 100 ≤ a 0 * q 0 ^ 100 := by
  induction n with
  | zero => exact ⟨h,le_rfl⟩
  | succ n ih =>
    obtain ⟨h1,h2⟩ := ih (fun i hi => step i (by omega))
    obtain ⟨d,hd,hu,he,hv⟩ := step n (Nat.lt_succ_self n) h1
    have hc' : (1+d/100)*q (n+1) ≤ q n := by
      apply (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 1+d/100)).trans
      rw [← mul_assoc]
      exact mul_le_of_le_one_left (hq n) (by nlinarith only [sq_nonneg d])
    have hd' : 1+d ≤ (1+d/100)^100 := by
      have h := one_add_mul_le_pow (by linarith : -2 ≤ d/100) 100
      rw [show (↑(100:ℕ):ℝ)*(d/100) = d by push_cast; ring] at h
      exact h
    refine ⟨(le_mul_of_one_le_left (hq _) (by linarith : 1 ≤ 1+d/100)).trans (hc'.trans h1), ?_⟩
    rw [he,mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (ha n).le) h2
    exact (mul_le_mul_of_nonneg_right hd' (pow_nonneg (hq _) _)).trans
      (by rw [← mul_pow]; exact pow_le_pow_left₀ (mul_nonneg (by positivity) (hq _)) hc' _)

set_option maxRecDepth 4096 in
theorem reduce {a b q t : ℝ} (ha : 0 < a) (hq : 0 ≤ q) (ht : 0 ≤ t)
    (hu : q ≤ 6/100) (hab : 2^140*a ≤ b) (h : b*t^100 ≤ a*q^100) :
    t ≤ 234/10000 := by
  have hc : q^100 ≤ 2^140*((234/10000:ℝ)^100) :=
    (pow_le_pow_left₀ hq hu 100).trans (by norm_num)
  have hm : 0 < (2:ℝ)^140*a := by
    with_reducible_and_instances exact mul_pos (pow_pos (show (0:ℝ) < 2 by norm_num) 140) ha
  have hle : (2^140*a)*t^100 ≤ (2^140*a)*(234/10000 : ℝ)^100 := calc
    _ ≤ b*t^100 := mul_le_mul_of_nonneg_right hab (pow_nonneg ht 100)
    _ ≤ a*q^100 := h
    _ ≤ a*(2^140*(234/10000 : ℝ)^100) := mul_le_mul_of_nonneg_left hc ha.le
    _ = _ := by rw [← mul_assoc, mul_comm a]
  with_reducible_and_instances
    exact (pow_le_pow_iff_left₀ ht (by norm_num) (by decide : 100 ≠ 0)).mp
      (le_of_mul_le_mul_left hle hm)

end Stretch
end Mettapedia.QuantumTheory.YangMills.TransferDefect

open MeasureTheory
namespace Mettapedia.QuantumTheory.YangMills.CompactTransferGap.WilsonCompact

universe u

variable {E : Type u} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (ν₀ : Measure E) [IsProbabilityMeasure ν₀]

/-- At fixed spatial side, any two even time lengths satisfying the
stretch condition give the four traces required in one comparison. -/
theorem wilson_stretch (d L : ℕ) (ψ : E → ℝ) (hψ : Continuous ψ) (β : ℝ)
    (hclass : ∀ g h, ψ (g * h * g⁻¹) = ψ h) (hinv : ∀ g, ψ g⁻¹ = ψ g)
    (hν : ν₀.map Inv.inv = ν₀) (t u : ℕ) (ht : Even (t+3)) (hu : Even (u+3))
    (δ : ℝ) (hd : 0 < δ) (hd' : δ ≤ 1/10000) (he : (t+3:ℝ)*(1+δ) = (u+3:ℝ)) :
    let Z := partition ν₀ d L ψ β
    TransferDefect.Stretch.Powers δ (Z t) (Z (2*t+3)) (Z u) (Z (2*u+3)) := by
  intro Z
  obtain ⟨ι, _, e, _, htr⟩ := even_wilson_trace ν₀ d L ψ hψ β hclass hinv hν
  obtain ⟨m,hm⟩ := ht
  obtain ⟨n,hn⟩ := hu
  have hh (i : ι) (k : ℕ) (hk : Even k) : |e i| ^ k = e i ^ k := by
    rw [← abs_pow, abs_of_nonneg (hk.pow_nonneg _)]
  have hw (i : ι) : (e i ^ (t+3)) ^ (1+δ) = e i ^ (u+3) := by
    rw [← hh i (t+3) ⟨_,hm⟩,← hh i (u+3) ⟨_,hn⟩,← Real.rpow_natCast_mul (abs_nonneg _)]
    rw [show ((↑(t+3:ℕ)):ℝ)*(1+δ) = ↑(u+3:ℕ) by push_cast; exact he,Real.rpow_natCast]
  refine TransferDefect.Stretch.Powers.of_hasSum hd hd' ?_
    (htr t (m-1) (by omega)) (partition_pos ν₀ d L ψ hψ β t) ?_ ?_ ?_
  · intro i
    rw [← hh i (t+3) ⟨_,hm⟩]
    positivity
  · simp_rw [← pow_mul, show (t+3)*2 = 2*t+3+3 by omega]
    exact htr (2*t+3) (t+2) (by omega)
  · simp_rw [hw]
    exact htr u (n-1) (by omega)
  · simp_rw [hw, ← pow_mul, show (u+3)*2 = 2*u+3+3 by omega]
    exact htr (2*u+3) (u+2) (by omega)

end Mettapedia.QuantumTheory.YangMills.CompactTransferGap.WilsonCompact
