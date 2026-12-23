import Mettapedia.ProbabilityTheory.HellingerCycle
import Mettapedia.ProbabilityTheory.ConditionalMoments
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Entropy of a short segment of a reversible bridge

On a cycle of length S, compare the law of an intermediate slice
to a free step of length d ignoring the far endpoint. The entropy cost
decreases with the distance to that endpoint. Telescoping costs uses
a logarithm of a trace ratio. The entropy of the thermal one-slice
marginal cancels, even when it is large.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Real

namespace Mettapedia.ProbabilityTheory.CyclicBridge

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]

private lemma ci {f : X → ℝ} (h : Continuous f) : Integrable f μ :=
  ConditionalMoments.integrable_continuous μ ⟨_,h⟩

private def rel (x y : ℝ) := x * (log x - log y)

private lemma tangent {x y a b : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ha : 0 < a) (hb : 0 < b) :
    x * (log a - log b + 1) - y * (a / b) ≤ rel x y := by
  have h := log_le_sub_one_of_pos (div_pos (mul_pos hy ha) (mul_pos hx hb))
  rw [log_div (by positivity) (by positivity), log_mul hy.ne' ha.ne',
    log_mul hx.ne' hb.ne'] at h
  have h' := mul_le_mul_of_nonneg_left h hx.le
  rw [mul_sub _ _ 1, show x * (y * a / (x * b)) = y * (a / b) by field_simp] at h'
  unfold rel
  linarith only [h']

private lemma root_le {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    (√p-√q)^2 ≤ rel p q - p + q := by
  have hu : 0 < √p := sqrt_pos.2 hp
  have hv : 0 < √q := sqrt_pos.2 hq
  have h := log_le_sub_one_of_pos (div_pos hv hu)
  rw [log_div hv.ne' hu.ne', log_sqrt hp.le, log_sqrt hq.le] at h
  have hh := mul_le_mul_of_nonneg_left h hp.le
  rw [mul_sub _ _ 1, show p * (√q / √p) = √p * √q by
    field_simp
    rw [sq_sqrt hp.le]] at hh
  unfold rel
  nlinarith only [hh, sq_sqrt hp.le, sq_sqrt hq.le]

private lemma log_sum {w f g : X → ℝ} {a b : ℝ}
    (cw : Continuous w) (cf : Continuous f) (cg : Continuous g)
    (pw : ∀ t, 0 ≤ w t) (pf : ∀ t, 0 < f t) (pg : ∀ t, 0 < g t)
    (ha : 0 < a) (hb : 0 < b)
    (hf : (∫ t, w t * f t ∂μ) = a) (hg : (∫ t, w t * g t ∂μ) = b) :
    rel a b ≤ ∫ t, w t * rel (f t) (g t) ∂μ := by
  have lf := cf.log (fun t => (pf t).ne')
  have lg := cg.log (fun t => (pg t).ne')
  have hl : Integrable (fun t => w t * f t * (log a - log b + 1)) μ := ci (by fun_prop)
  have hr : Integrable (fun t => w t * g t * (a / b)) μ := ci (by fun_prop)
  have h := integral_mono (hl.sub hr)
    (show Integrable (fun t => w t * rel (f t) (g t)) μ from
      ci (cw.mul (cf.mul (lf.sub lg)))) fun t => by
        dsimp
        rw [mul_assoc, mul_assoc (w t) (g t), ← mul_sub]
        exact mul_le_mul_of_nonneg_left (tangent (pf t) (pg t) ha hb) (pw t)
  simp only [Pi.sub_apply] at h
  rw [integral_sub hl hr, integral_mul_const, integral_mul_const, hf, hg,
    mul_div_cancel₀ _ hb.ne'] at h
  unfold rel at *
  linarith only [h]

/-- Strictly positive continuous transition densities, indexed by
positive integer times. The entry at zero is unused. -/
structure Walk (μ : Measure X) where
  K : ℕ → X × X → ℝ
  cont : ∀ {n}, 0 < n → Continuous (K n)
  pos : ∀ {n}, 0 < n → ∀ p, 0 < K n p
  rev : ∀ {n}, 0 < n → ∀ x y, K n (x,y) = K n (y,x)
  unit : ∀ {n}, 0 < n → ∀ x, (∫ y, K n (x,y) ∂μ) = 1
  step : ∀ {m n}, 0 < m → 0 < n → ∀ x y,
    (∫ z, K m (x,z) * K n (z,y) ∂μ) = K (m+n) (x,y)

namespace Walk

variable (P : Walk μ) {m n d e : ℕ}

def trace (m : ℕ) := ∫ x, P.K m (x,x) ∂μ

def test (n : ℕ) (f : X × X → ℝ) :=
  ∫ x, ∫ y, P.K n (x,y) * f (x,y) ∂μ ∂μ

def entropy (m n : ℕ) := P.test n fun p => P.K m p * log (P.K m p)

def cost (m d n : ℕ) := P.entropy m (n+d) - P.entropy (m+d) n

private def loss (m d : ℕ) (p : X × X) :=
  ∫ a, P.K d (p.1,a) * rel (P.K m (a,p.2)) (P.K (m+d) p) ∂μ


variable [SecondCountableTopology X]

omit [SecondCountableTopology X] [CompactSpace X] [BorelSpace X] [IsProbabilityMeasure μ] in
lemma clog (hm : 0 < m) : Continuous (fun p => log (P.K m p)) :=
  (P.cont hm).log (fun p => (P.pos hm p).ne')

omit [SecondCountableTopology X] in
private lemma crel {Y : Type*} [TopologicalSpace Y] {f g : Y → ℝ}
    (cf : Continuous f) (cg : Continuous g) (pf : ∀ t, 0 < f t) (pg : ∀ t, 0 < g t) :
    Continuous (fun y => rel (f y) (g y)) :=
  cf.mul ((cf.log (fun t => (pf t).ne')).sub (cg.log (fun t => (pg t).ne')))

omit [SecondCountableTopology X] in
@[local fun_prop] private lemma cavg {Y : Type*} [TopologicalSpace Y]
    [CompactSpace Y] [SecondCountableTopology Y]
    {f : Y → X → ℝ} (h : Continuous (Function.uncurry f)) :
    Continuous (fun s => ∫ x, f s x ∂μ) :=
  ConditionalMoments.continuous_integral_compact μ _ h

private lemma closs (hm : 0 < m) (hd : 0 < d) : Continuous (P.loss m d) := by
  have cd := P.cont hd
  have cm := P.cont hm
  have cmd := P.cont (Nat.add_pos_left hm d)
  unfold loss
  apply cavg
  unfold Function.uncurry
  exact Continuous.mul (by fun_prop)
    (crel (by fun_prop) (by fun_prop) (fun _ => P.pos hm _)
      (fun _ => P.pos (Nat.add_pos_left hm d) _))

private lemma test_mono (hn : 0 < n) {f g : X × X → ℝ}
    (cf : Continuous f) (cg : Continuous g) (h : ∀ p, f p ≤ g p) :
    P.test n f ≤ P.test n g := by
  have cn := P.cont hn
  unfold test
  refine integral_mono (ci (by fun_prop)) (ci (by fun_prop)) fun x => ?_
  exact integral_mono (ci (by fun_prop)) (ci (by fun_prop)) fun y =>
    mul_le_mul_of_nonneg_left (h _) (P.pos hn _).le

private lemma test_sub (hn : 0 < n) {f g : X × X → ℝ}
    (cf : Continuous f) (cg : Continuous g) :
    P.test n (f-g) = P.test n f - P.test n g := by
  have cn := P.cont hn
  simp only [test, Pi.sub_apply, mul_sub]
  rw [← integral_sub (ci (by fun_prop)) (ci (by fun_prop))]
  exact integral_congr_ae (ae_of_all _ fun x =>
    integral_sub (ci (by fun_prop)) (ci (by fun_prop)))

private lemma test_swap (hn : 0 < n) {f : X × X → ℝ} (cf : Continuous f) :
    P.test n (fun p => f p.swap) = P.test n f := by
  have cn := P.cont hn
  unfold test
  rw [integral_integral_swap (ci (by fun_prop))]
  refine integral_congr_ae (ae_of_all _ fun x => integral_congr_ae (ae_of_all _ fun y => ?_))
  dsimp only [Prod.swap_prod_mk]
  rw [P.rev hn]

private lemma shift_right (hn : 0 < n) (hd : 0 < d)
    {f : X × X → ℝ} (cf : Continuous f) :
    P.test n (fun p => ∫ z, P.K d (p.2,z) * f (p.1,z) ∂μ) =
      P.test (n+d) f := by
  have cn := P.cont hn
  have cd := P.cont hd
  unfold test
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [← integral_const_mul, ← mul_assoc]
  rw [integral_integral_swap (ci (by fun_prop))]
  simp only [integral_mul_const, P.step hn hd]

private lemma shift_left (hn : 0 < n) (hd : 0 < d)
    {f : X × X → ℝ} (cf : Continuous f) :
    P.test n (fun p => ∫ z, P.K d (p.1,z) * f (z,p.2) ∂μ) =
      P.test (n+d) f := by
  have cd := P.cont hd
  rw [← P.test_swap hn (by fun_prop),
    ← P.test_swap (Nat.add_pos_left hn d) cf]
  exact P.shift_right hn hd (f := fun p => f p.swap) (by fun_prop)


private lemma cost_eq (hm : 0 < m) (hd : 0 < d) (hn : 0 < n) :
    P.cost m d n = P.test n (P.loss m d) := by
  let f (i : ℕ) (p : X × X) := P.K i p * log (P.K i p)
  have cf {i : ℕ} (hi : 0 < i) : Continuous (f i) := (P.cont hi).mul (P.clog hi)
  have cmd := Nat.add_pos_left hm d
  let g (p : X × X) := ∫ z, P.K d (p.1,z) * f m (z,p.2) ∂μ
  have cd := P.cont hd
  have cm := P.cont hm
  have lm := P.clog hm
  have cfm := cf hm
  have cg : Continuous g := by unfold g; fun_prop
  have key : P.loss m d = g - f (m+d) := by
    funext p
    have cs : Continuous (fun z => log (P.K m (z,p.2))) :=
      lm.comp (continuous_id.prodMk continuous_const)
    simp only [loss, rel, mul_sub, Pi.sub_apply, g, f]
    rw [integral_sub (ci (by fun_prop)) (ci (by fun_prop))]
    simp only [← mul_assoc, integral_mul_const, P.step hd hm, add_comm d m]
  rw [key, P.test_sub hn cg (cf cmd)]
  unfold g
  rw [P.shift_left hn hd cfm]
  rfl

private lemma loss_step (hm : 0 < m) (hd : 0 < d) (he : 0 < e) (p : X × X) :
    P.loss (m+e) d p ≤ ∫ z, P.K e (p.2,z) * P.loss m d (p.1,z) ∂μ := by
  have ce := P.cont he
  have cd := P.cont hd
  have cm := P.cont hm
  have md := Nat.add_pos_left hm d
  have cmd := P.cont md
  have me := Nat.add_pos_left hm e
  have med := Nat.add_pos_left me d
  have cme := P.cont me
  have cmed := P.cont med
  have c₀ : Continuous (fun q : X × X =>
      rel (P.K m (q.1,q.2)) (P.K (m+d) (p.1,q.2))) :=
    crel (by fun_prop) (by fun_prop) (fun _ => P.pos hm _) (fun _ => P.pos md _)
  have c₁ : Continuous (fun a =>
      rel (P.K (m+e) (a,p.2)) (P.K (m+e+d) p)) :=
    crel (by fun_prop) (by fun_prop) (fun _ => P.pos me _) (fun _ => P.pos med _)
  have move {i : ℕ} (hi : 0 < i) (x : X) :
      (∫ z, P.K e (p.2,z)*P.K i (x,z) ∂μ) = P.K (i+e) (x,p.2) := by
    simp_rw [P.rev he p.2, mul_comm (P.K e _)]
    exact P.step hi he x p.2
  have c₂ : Continuous (fun q : X × X =>
      rel (P.K m (q.2,q.1)) (P.K (m+d) (p.1,q.1))) := c₀.comp continuous_swap
  unfold loss
  simp only [← integral_const_mul]
  rw [integral_integral_swap (ci (by fun_prop))]
  simp only [mul_left_comm (P.K e _) (P.K d _)]
  simp_rw [integral_const_mul]
  refine integral_mono (ci (by fun_prop)) (ci (by fun_prop)) fun a => ?_
  refine mul_le_mul_of_nonneg_left ?_ (P.pos hd _).le
  exact log_sum (by fun_prop) (by fun_prop) (by fun_prop) (fun _ => (P.pos he _).le)
    (fun _ => P.pos hm _) (fun _ => P.pos md _) (P.pos me _) (P.pos med _)
    (move hm a) (by rw [move md, add_right_comm])

/-- Moving the endpoint farther away at fixed total length can only
decrease the cost of replacing the first step by a free transition. -/
theorem cost_step (hm : 0 < m) (hd : 0 < d) (he : 0 < e) (hn : 0 < n) :
    P.cost (m+e) d n ≤ P.cost m d (n+e) := by
  have ce := P.cont he
  have cl := P.closs hm hd
  rw [P.cost_eq (by omega) hd hn, P.cost_eq hm hd (by omega),
    ← P.shift_right hn he cl]
  exact P.test_mono hn (P.closs (by omega) hd) (by fun_prop) (P.loss_step hm hd he)


omit [SecondCountableTopology X] in
lemma trace_pos (hm : 0 < m) : 0 < P.trace m := by
  have cm := P.cont hm
  unfold trace
  rw [integral_pos_iff_support_of_nonneg (fun _ => (P.pos hm _).le) (ci (by fun_prop))]
  have hs : Function.support (fun x => P.K m (x,x)) = Set.univ := by
    ext x; simp [(P.pos hm _).ne']
  simp [hs]

omit [SecondCountableTopology X] [CompactSpace X] [BorelSpace X]
    [IsProbabilityMeasure μ] in
private lemma diag (hm : 0 < m) (hn : 0 < n) (x : X) :
    (∫ y, P.K n (x,y) * P.K m (x,y) ∂μ) = P.K (m+n) (x,x) := by
  simp_rw [mul_comm (P.K n _), P.rev hn x]
  exact P.step hm hn x x

omit [SecondCountableTopology X] in
lemma diag_log {u : ℕ} (hu : 0 < u) (x y : X) :
    2 * log (P.K (u+u) (x,y)) ≤
      log (P.K (u+u) (x,x)) + log (P.K (u+u) (y,y)) := by
  have cu := P.cont hu
  have hh := HellingerCycle.observe (μ := μ)
    (fun z => mul_self_nonneg (P.K u (x,z))) (fun z => mul_self_nonneg (P.K u (y,z)))
    (ci (by fun_prop)) (ci (by fun_prop))
  rw [P.diag hu hu, P.diag hu hu] at hh
  simp only [← sq, sqrt_sq (P.pos hu _).le] at hh
  simp_rw [P.rev hu y, P.step hu hu] at hh
  have hup := Nat.add_pos_left hu u
  have hl := Real.log_le_log (P.pos hup _) hh
  rw [log_mul (sqrt_pos.mpr (P.pos hup _)).ne' (sqrt_pos.mpr (P.pos hup _)).ne',
    log_sqrt (P.pos hup _).le, log_sqrt (P.pos hup _).le] at hl
  linarith

def diagonalEntropy (n : ℕ) :=
  ∫ x, P.K n (x,x) * log (P.K n (x,x)) ∂μ

lemma lower (hm : 0 < m) (hn : 0 < n) :
    P.diagonalEntropy (m+n) ≤ P.entropy m n := by
  have cm := P.cont hm
  have cn := P.cont hn
  have c := P.cont (Nat.add_pos_left hm n)
  have lm := P.clog hm
  have l := P.clog (Nat.add_pos_left hm n)
  have lc : Continuous (fun x => log (P.K (m+n) (x,x))) :=
    l.comp (continuous_id.prodMk continuous_id)
  have cc : Continuous (fun p => P.K m p * log (P.K m p)) := cm.mul lm
  unfold diagonalEntropy entropy test
  refine integral_mono (ci (by fun_prop)) (ci (by fun_prop)) fun x => ?_
  have h := log_sum (μ := μ) (w := fun y => P.K n (x,y)) (f := fun y => P.K m (x,y))
    (g := fun _ => 1) (by fun_prop) (by fun_prop) continuous_const
    (fun _ => (P.pos hn _).le) (fun _ => P.pos hm _) (fun _ => zero_lt_one)
    (P.pos (Nat.add_pos_left hm n) (x,x)) zero_lt_one (P.diag hm hn x)
    (by simpa using P.unit hn x)
  simpa only [rel, log_one, sub_zero] using h

private lemma diag_upper (hm : 0 < m) (hn : 0 < n)
    (h : ∀ x y, 2 * log (P.K m (x,y)) ≤ log (P.K m (x,x)) + log (P.K m (y,y))) :
    P.entropy m n ≤ ∫ x, P.K (m+n) (x,x) * log (P.K m (x,x)) ∂μ := by
  let f (p : X × X) := P.K m p * log (P.K m (p.1,p.1))
  let g (p : X × X) := P.K m p * log (P.K m p)
  have cm := P.cont hm
  have cn := P.cont hn
  have lm := P.clog hm
  have cg : Continuous g := cm.mul lm
  have cf : Continuous f := cm.mul (lm.comp (continuous_fst.prodMk continuous_fst))
  have cf' : Continuous (fun p => f (Prod.swap p)) := cf.comp continuous_swap
  have e : P.test n f = ∫ x, P.K (m+n) (x,x) * log (P.K m (x,x)) ∂μ := by
    simp only [f, test, ← mul_assoc, integral_mul_const, P.diag hm hn]
  have key (p : X × X) : (g-f) p ≤ ((fun p : X × X => f p.swap) - g) p := by
    rcases p with ⟨x,y⟩
    simp only [Pi.sub_apply, f, g, Prod.swap_prod_mk, P.rev hm y x]
    linarith only [mul_le_mul_of_nonneg_left (h x y) (P.pos hm (x,y)).le]
  have a := P.test_mono hn (cg.sub cf) (cf'.sub cg) key
  rw [P.test_sub hn cg cf, P.test_sub hn cf' cg, P.test_swap hn cf] at a
  change P.test n g ≤ _
  rw [← e]
  linarith only [a]


lemma upper (hm : 0 < m) (hn : 0 < n)
    (h : ∀ x y, 2 * log (P.K m (x,y)) ≤ log (P.K m (x,x)) + log (P.K m (y,y))) :
    P.entropy m n ≤ P.diagonalEntropy (m+n) +
      P.trace (m+n) * log (P.trace m / P.trace (m+n)) := by
  have ht := Nat.add_pos_left hm n
  have cm := P.cont hm
  have ct := P.cont ht
  have lm : Continuous (fun x => log (P.K m (x,x))) :=
    (P.clog hm).comp (continuous_id.prodMk continuous_id)
  have lt : Continuous (fun x => log (P.K (m+n) (x,x))) :=
    (P.clog ht).comp (continuous_id.prodMk continuous_id)
  have a := P.trace_pos ht
  have b := P.trace_pos hm
  have hh := log_sum (μ := μ) (w := fun _ => 1)
    (f := fun x => P.K (m+n) (x,x)) (g := fun x => P.K m (x,x))
    continuous_const (by fun_prop) (by fun_prop)
    (fun _ => zero_le_one) (fun _ => P.pos ht _) (fun _ => P.pos hm _)
    a b (by simp only [one_mul, trace]) (by simp only [one_mul, trace])
  simp only [one_mul, rel, mul_sub] at hh
  rw [integral_sub (ci (by fun_prop)) (ci (by fun_prop))] at hh
  refine (P.diag_upper hm hn h).trans ?_
  rw [log_div b.ne' a.ne']
  unfold diagonalEntropy
  linarith only [hh]

/-- Integrated squared distance between the square roots of the free
and the bridge densities, before division by the total trace. -/
def rootCost (m d n : ℕ) :=
  P.test n fun p =>
    ∫ a, P.K d (p.1,a) * (√(P.K m (a,p.2)) - √(P.K (m+d) p))^2 ∂μ

lemma rootCost_le (hm : 0 < m) (hd : 0 < d) (hn : 0 < n) :
    P.rootCost m d n ≤ P.cost m d n := by
  have cd := P.cont hd
  have cm := P.cont hm
  have cmd := P.cont (Nat.add_pos_left hm d)
  rw [P.cost_eq hm hd hn]
  refine P.test_mono hn (by fun_prop) (P.closs hm hd) fun p => ?_
  have cr : Continuous (fun a =>
      rel (P.K m (a,p.2)) (P.K (m+d) p)) :=
    crel (by fun_prop) continuous_const (fun _ => P.pos hm _)
      (fun _ => P.pos (Nat.add_pos_left hm d) _)
  let f (a : X) := P.K d (p.1,a) *
    (rel (P.K m (a,p.2)) (P.K (m+d) p) - P.K m (a,p.2) + P.K (m+d) p)
  refine le_trans (b := ∫ a, f a ∂μ)
    (integral_mono (ci (by fun_prop)) (ci (by unfold f; fun_prop))
      fun a => mul_le_mul_of_nonneg_left (root_le (P.pos hm _)
        (P.pos (Nat.add_pos_left hm d) _)) (P.pos hd _).le) ?_
  simp only [f, loss, mul_add, mul_sub]
  rw [integral_add (ci (by fun_prop)) (ci (by fun_prop)),
    integral_sub (ci (by fun_prop)) (ci (by fun_prop)), P.step hd hm,
    integral_mul_const, P.unit hd, one_mul, add_comm d m, sub_add_cancel]


private lemma telescope (hm : 0 < m) (hd : 0 < d) (hn : 0 < n) (l : ℕ) :
    ((l:ℝ)+1) * P.cost (m+l*d) d n ≤
      P.entropy m (n+(l+1)*d) - P.entropy (m+(l+1)*d) n := by
  induction l generalizing n with
  | zero => simp [cost]
  | succ l ih =>
    have step := P.cost_step (m := m+l*d) (by omega) hd hd hn
    have h := mul_le_mul_of_nonneg_left step (show (0:ℝ) ≤ l+1 by positivity)
    have prev := h.trans (ih (Nat.add_pos_left hn d))
    rw [Nat.cast_succ]
    simp only [add_mul, one_mul, ← add_assoc] at prev ⊢
    rw [add_right_comm n d (l*d)] at prev
    unfold cost at prev ⊢
    linarith only [prev]

/-- At fixed period S = m + (l+1)d + n, a bridge extending for
m + (l+1)d steps reveals at most a fraction 1/(l+1) of the log
trace ratio in its first d steps. The densities are unnormalized. -/
theorem entropy_bound (hm : 0 < m) (hd : 0 < d) (hn : 0 < n) (l : ℕ)
    (diag_bound : ∀ x y, 2 * log (P.K m (x,y)) ≤
      log (P.K m (x,x)) + log (P.K m (y,y))) :
    ((l:ℝ)+1) * P.cost (m+l*d) d n ≤
      P.trace (m+(l+1)*d+n) * log (P.trace m / P.trace (m+(l+1)*d+n)) := by
  have above := P.upper hm (Nat.add_pos_left hn ((l+1)*d)) diag_bound
  have below := P.lower (Nat.add_pos_left hm ((l+1)*d)) hn
  rw [show m+(n+(l+1)*d) = m+(l+1)*d+n by omega] at above
  exact (P.telescope hm hd hn l).trans (by linarith only [above, below])

/-- The same estimate controls the integrated squared Hellinger distance. -/
theorem bridge_bound (hm : 0 < m) (hd : 0 < d) (hn : 0 < n) (l : ℕ)
    (diag_bound : ∀ x y, 2 * log (P.K m (x,y)) ≤
      log (P.K m (x,x)) + log (P.K m (y,y))) :
    ((l:ℝ)+1) * P.rootCost (m+l*d) d n ≤
      P.trace (m+(l+1)*d+n) * log (P.trace m / P.trace (m+(l+1)*d+n)) := by
  have cost := mul_le_mul_of_nonneg_left (P.rootCost_le (m := m+l*d) (by omega) hd hn)
    (show (0:ℝ) ≤ l+1 by positivity)
  exact cost.trans (P.entropy_bound hm hd hn l diag_bound)

/-- The diagonal bound follows from reversibility for an even
starting time, without an assumption about the sign of the spectrum. -/
theorem bridge_even {u : ℕ} (hu : 0 < u) (hd : 0 < d) (hn : 0 < n) (l : ℕ) :
    ((l:ℝ)+1) * P.rootCost (u+u+l*d) d n ≤
      P.trace (u+u+(l+1)*d+n) * log (P.trace (u+u) / P.trace (u+u+(l+1)*d+n)) :=
  P.bridge_bound (Nat.add_pos_left hu u) hd hn l (P.diag_log hu)

end Walk
end Mettapedia.ProbabilityTheory.CyclicBridge
