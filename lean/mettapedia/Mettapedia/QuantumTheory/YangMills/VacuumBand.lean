import Mettapedia.QuantumTheory.YangMills.VacuumQuantization
import Mettapedia.QuantumTheory.YangMills.VacuumScale

/-!
# A spatial vacuum test for a positive transfer gap above a finite band

The only large-size estimate in the test concerns the minimum energy
on spatial cubes. Both the rectangular vacuum comparison and the control
of multiplicities come from the positive thermal sums. Energies have
the common infinite-volume vacuum density removed.
-/

set_option autoImplicit false
noncomputable section
open Real Set Filter Topology

namespace Mettapedia.QuantumTheory.YangMills.TransferDefect.Band

abbrev Energy (ι : Type*) := ℝ → ℝ → ℝ → ι → ℝ

variable {ι : Type*} {Z : Boxes} {E : Energy ι}

/-- The trace is taken with multiplicity. There is a state of
nonpositive energy on each spatial cube. -/
structure Law (Z : Boxes) (E : Energy ι) : Prop where
  rotate : ∀ a b c d, Z a b c d = Z b c d a
  cube : ∀ t, 0 < t → ∃ i, E t t t i ≤ 0
  cut : ∀ t b c d, 0 < t → 0 < b → 0 < c → 0 < d →
    HasSum (fun i => exp (-t*E b c d i)) (Z t b c d)

def diagonal (Z : Boxes) (x : ℝ) := Z x x x x

/-- An upper bound for the gain per unit of added volume.
The periods in one row are bounded below by the first argument. -/
def Ground (E : Energy ι) (x a : ℝ) : Prop :=
  ∀ b c d, x ≤ b → x ≤ c → x ≤ d → ∀ i, -E b c d i ≤ b*c*d*a

namespace Law

variable (h : Law Z E) {t x a b c d u : ℝ}
include h

theorem spectral : Spectral ι Z := by
  refine ⟨h.rotate,?_⟩
  intro t b c d ht hb hc hd
  refine ⟨fun i => exp (-t*E b c d i), fun _ => (exp_pos _).le, ?_⟩
  intro k hk
  refine (h.cut _ _ _ _ (by positivity) hb hc hd).congr_fun ?_
  intro i
  rw [← exp_nat_mul]
  congr 1
  ring

lemma term (ht : 0 < t) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (i : ι) :
    exp (-t * E b c d i) ≤ Z t b c d := by
  have hh := h.cut _ _ _ _ ht hb hc hd
  exact (hh.summable.le_tsum i (fun _ _ => (exp_pos _).le)).trans_eq hh.tsum_eq

lemma pos (ht : 0 < t) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) : 0 < Z t b c d := by
  obtain ⟨i,_⟩ := h.cube _ ht
  exact (exp_pos _).trans_le (h.term ht hb hc hd i)

lemma one (ht : 0 < t) : 1 ≤ diagonal Z t := by
  obtain ⟨i,hi⟩ := h.cube _ ht
  exact (one_le_exp_iff.2 (by nlinarith : 0 ≤ -t*E t t t i)).trans (h.term ht ht ht ht i)

private lemma inc (ht : 0 < t) (hu : t ≤ u)
    (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (he : ∀ i, -E b c d i ≤ a) :
    log (Z u b c d) - log (Z t b c d) ≤ (u-t)*a := by
  rw [← log_div (h.pos (ht.trans_le hu) hb hc hd).ne' (h.pos ht hb hc hd).ne',
    log_le_iff_le_exp (div_pos (h.pos (ht.trans_le hu) hb hc hd) (h.pos ht hb hc hd)),
    div_le_iff₀ (h.pos ht hb hc hd)]
  refine hasSum_le ?_ (h.cut _ _ _ _ (ht.trans_le hu) hb hc hd)
    ((h.cut _ _ _ _ ht hb hc hd).mul_left _)
  intro i
  rw [← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (he i) (sub_nonneg.mpr hu)]

private lemma relative (ht : 0 < t) (hu : t ≤ u)
    (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    log (Z u b c d) ≤ (u/t) * log (Z t b c d) := by
  have he (i) : -E b c d i ≤ log (Z t b c d)/t := by
    rw [le_div_iff₀ ht,le_log_iff_exp_le (h.pos ht hb hc hd),mul_comm]
    simpa [neg_mul,mul_neg] using h.term ht hb hc hd i
  have hh := h.inc ht hu hb hc hd he
  rw [sub_le_iff_le_add] at hh
  exact hh.trans_eq (by field_simp; ring)

private lemma spatial (ht : 0 < t) (hx : 0 < x)
    (hb : x ≤ b) (hc : x ≤ c) (hd : x ≤ d) :
    log (Z t b c d) ≤ b*c*d/x^3 * log (Z t x x x) := by
  have hc' := hx.trans_le hc
  have hd' := hx.trans_le hd
  rw [h.rotate]
  have h₁ := h.relative hx hb hc' hd' ht
  rw [h.rotate x] at h₁
  have h₂ := h.relative hx hc hd' ht hx
  rw [h.rotate x] at h₂
  have h₃ := h.relative hx hd ht hx hx
  rw [h.rotate x] at h₃
  refine (h₁.trans (mul_le_mul_of_nonneg_left (h₂.trans
    (mul_le_mul_of_nonneg_left h₃ (by positivity))) (div_nonneg (hx.trans_le hb).le hx.le))).trans_eq ?_
  ring

/-- A cubic vacuum estimate propagates to all spatial boxes
whose three sides are at least x. -/
theorem rectangular (hx : 0 < x)
    (he : ∀ i, -E x x x i ≤ x^3 * a) : Ground E x a := by
  intro b c d hb hc hd i
  have h₀ : 0 ≤ b*c*d/x^3 :=
    div_nonneg (mul_nonneg (mul_nonneg (hx.trans_le hb).le (hx.trans_le hc).le)
      (hx.trans_le hd).le) (by positivity)
  have hh (t) (ht : 1 ≤ t) :
      t * (-E b c d i - b*c*d*a) ≤ (b*c*d/x^3)*(log (Z 1 x x x)-x^3*a) := by
    have h₁ := h.term (zero_lt_one.trans_le ht) (hx.trans_le hb) (hx.trans_le hc)
      (hx.trans_le hd) i
    rw [← le_log_iff_exp_le (h.pos (zero_lt_one.trans_le ht) (hx.trans_le hb)
      (hx.trans_le hc) (hx.trans_le hd))] at h₁
    have h₂ := h.spatial (zero_lt_one.trans_le ht) hx hb hc hd
    have h₃ := h.inc zero_lt_one ht hx hx hx he
    have h₄ := mul_le_mul_of_nonneg_left h₃ h₀
    rw [mul_sub] at h₄
    have e : b*c*d/x^3 * ((t-1)*(x^3*a)) = (t-1)*(b*c*d*a) := by field_simp
    rw [e] at h₄
    rw [mul_sub,mul_sub,show b*c*d/x^3*(x^3*a)=b*c*d*a by field_simp]
    linarith only [h₁,h₂,h₄]
  by_contra! hgt
  let L := (b*c*d/x^3)*(log (Z 1 x x x)-x^3*a)
  let r := -E b c d i - b*c*d*a
  have hr : 0 < r := sub_pos.mpr hgt
  have hm : L/r < max 1 (L/r+1) := lt_max_of_lt_right (by linarith)
  exact (not_lt.mpr (hh _ (le_max_left 1 _))) ((div_lt_iff₀ hr).mp hm)


theorem compare {t' b' c' d' : ℝ} (hx : 0 < x) (hg : Ground E x a)
    (ht : x ≤ t) (hb : x ≤ b) (hc : x ≤ c) (hd : x ≤ d)
    (ht' : t ≤ t') (hb' : b ≤ b') (hc' : c ≤ c') (hd' : d ≤ d') :
    log (Z t' b' c' d') - log (Z t b c d) ≤ (t'*b'*c'*d'-t*b*c*d)*a := by
  have H (s u v w y : ℝ) (hs : x ≤ s) (hu : x ≤ u) (hv : x ≤ v)
      (hw : x ≤ w) (hy : s ≤ y) :
      log (Z u v w y) - log (Z s u v w) ≤ (y-s)*(u*v*w*a) := by
    rw [← h.rotate y]
    exact h.inc (hx.trans_le hs) hy (hx.trans_le hu) (hx.trans_le hv)
      (hx.trans_le hw) (hg _ _ _ hu hv hw)
  linarith only [H _ _ _ _ _ ht hb hc hd ht',H _ _ _ _ _ hb hc hd (ht.trans ht') hb',
    H _ _ _ _ _ hc hd (ht.trans ht') (hb.trans hb') hc',
    H _ _ _ _ _ hd (ht.trans ht') (hb.trans hb') (hc.trans hc') hd']

private lemma scale (hx : 0 < x) (hg : Ground E x (a/x^4)) (ht : x ≤ t) :
    log (diagonal Z t) - log (diagonal Z x) ≤ ((t/x)^4-1)*a := by
  refine (h.compare hx hg le_rfl le_rfl le_rfl le_rfl ht ht ht ht).trans_eq ?_
  field_simp

private lemma first (hx : 0 < x) (hg : Ground E x (a/x^4)) :
    ∃ (w : ι → ℝ) (b : ℝ),
      (∀ i, w i ∈ Icc 0 1) ∧ HasSum w (diagonal Z x * exp (-a)) ∧
      HasSum (fun i => w i ^ 2) b ∧ diagonal Z (2*x) ≤ b * exp (16*a) := by
  have h₂ : x ≤ 2*x := by linarith
  have h₂' := hx.trans_le h₂
  refine ⟨fun i => exp (-x * E x x x i) * exp (-a), Z (2*x) x x x * exp (-(2*a)),
    ?_,(h.cut _ _ _ _ hx hx hx hx).mul_right _,?_,?_⟩
  · intro i
    refine ⟨by positivity,?_⟩
    dsimp only
    rw [← exp_add,exp_le_one_iff]
    have hm := mul_le_mul_of_nonneg_left (hg _ _ _ le_rfl le_rfl le_rfl i) hx.le
    rw [show x*(x*x*x*(a/x^4))=a by field_simp] at hm
    linarith
  · refine ((h.cut _ _ _ _ h₂' hx hx hx).mul_right _).congr_fun ?_
    intro i
    dsimp only
    rw [← exp_add,← exp_nat_mul,← exp_add]
    push_cast
    congr 1
    ring
  · rw [mul_assoc, ← exp_add, mul_comm (Z _ _ _ _), ← div_le_iff₀ (h.pos h₂' hx hx hx),
      diagonal, ← log_le_iff_le_exp (div_pos (h.pos h₂' h₂' h₂' h₂') (h.pos h₂' hx hx hx)),
      log_div (h.pos h₂' h₂' h₂' h₂').ne' (h.pos h₂' hx hx hx).ne']
    refine (h.compare hx hg h₂ le_rfl le_rfl le_rfl le_rfl h₂ h₂ h₂).trans_eq ?_
    field_simp
    ring


theorem integer (ha : 0 < a) (ha' : a < 1/4)
    (hg : ∀ᶠ x in atTop, Ground E x (a/log x/x^4)) :
    ∃ N : ℕ, 0 < N ∧ Tendsto (diagonal Z) atTop (𝓝 (N:ℝ)) := by
  have hp : ∀ᶠ y in atTop, 1 ≤ diagonal Z y := (eventually_gt_atTop 0).mono
    (fun _ hy => h.one hy)
  have he : ∀ᶠ x in atTop, 0 < x ∧ 0 < log x ∧ Ground E x (a/log x/x^4) := by
    filter_upwards [eventually_gt_atTop 1,hg] with x hx h'
    exact ⟨zero_lt_one.trans hx,log_pos hx,h'⟩
  have hh := sublog ha ha' (hp.mono fun _ hy => zero_lt_one.trans_le hy)
    (he.mono fun x hx y hy => h.scale hx.1 hx.2.2 hy)
  refine Rounding.limit (of_vacuum (ι := ι) (A := fun x => a/log x) hp
    (he.mono (fun _ hx => (div_pos ha hx.2.1).le)) ?_ ?_ ?_) hp
  · simpa only [zero_mul, div_mul_eq_mul_div, mul_div_assoc] using hh.mul_const a
  · filter_upwards [he] with x hx t ht
    have hu := h.scale hx.1 hx.2.2 ht.1
    have hv : (t/x)^4 ≤ 2^4 := pow_le_pow_left₀ (div_nonneg (hx.1.le.trans ht.1) hx.1.le)
      ((div_le_iff₀ hx.1).2 ht.2) _
    have ht' := hx.1.trans_le ht.1
    have hl := h.pos hx.1 hx.1 hx.1 hx.1
    change 0 < diagonal Z x at hl
    rw [mul_comm (diagonal _ _),← div_le_iff₀ hl,
      ← log_le_iff_le_exp (div_pos (zero_lt_one.trans_le (h.one ht')) hl),
      log_div (zero_lt_one.trans_le (h.one ht')).ne' hl.ne']
    exact hu.trans (mul_le_mul_of_nonneg_right (by linarith) (div_pos ha hx.2.1).le)
  · exact he.mono (fun _ hx => h.first hx.1 hx.2.2)


private lemma window (hx : 0 < x) (hg : Ground E x (a/x^4)) (ha : 0 ≤ a)
    (ht : t ∈ Icc x (16*x)) (hb : b ∈ Icc x (16*x))
    (hc : c ∈ Icc x (16*x)) (hd : d ∈ Icc x (16*x)) :
    diagonal Z (16*x) * exp (-(16^4*a)) ≤ Z t b c d ∧
      Z t b c d ≤ diagonal Z x * exp (16^4*a) := by
  have ht' := hx.trans_le ht.1
  have hb' := hx.trans_le hb.1
  have hc' := hx.trans_le hc.1
  have hd' := hx.trans_le hd.1
  have hz := h.pos ht' hb' hc' hd'
  have hu : 0 < diagonal Z (16*x) := zero_lt_one.trans_le (h.one (by positivity))
  have hl : 0 < diagonal Z x := zero_lt_one.trans_le (h.one hx)
  have he : (16*x)*(16*x)*(16*x)*(16*x)*(a/x^4) = 16^4*a := by field_simp
  have hp := mul_le_mul_of_nonneg_right
    (show t*b*c*d ≤ (16*x)*(16*x)*(16*x)*(16*x) by
      gcongr <;> first | exact ht.2 | exact hb.2 | exact hc.2 | exact hd.2)
    (show 0 ≤ a/x^4 by positivity)
  have h₁ := h.compare hx hg ht.1 hb.1 hc.1 hd.1 ht.2 hb.2 hc.2 hd.2
  have h₂ := h.compare hx hg le_rfl le_rfl le_rfl le_rfl ht.1 hb.1 hc.1 hd.1
  rw [← log_le_log_iff (mul_pos hu (exp_pos _)) hz,← log_le_log_iff hz (mul_pos hl (exp_pos _)),
    log_mul hu.ne' (exp_pos _).ne', log_mul hl.ne' (exp_pos _).ne', log_exp, log_exp]
  unfold diagonal
  constructor <;> linarith only [he,hp,h₁,h₂,show 0 ≤ t*b*c*d*(a/x^4) by positivity,
    show 0 ≤ x*x*x*x*(a/x^4) by positivity]

/-- The diagonal trace and a vanishing bound for the magnitude of the
negative ground energy in units of the inverse side suffice for every
bounded aspect ratio used by the transfer argument. -/
theorem close_of_limit {N : ℕ} {A : ℝ → ℝ}
    (hn : Tendsto (diagonal Z) atTop (𝓝 (N:ℝ)))
    (h₀ : Tendsto A atTop (𝓝 0))
    (he : ∀ᶠ x in atTop, Ground E x (A x/x^4)) :
    ∃ s : ℝ, 0 < s ∧ Close Z N s (1/(2*10^18)) := by
  have hl := hn.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 16))
  have hi := h₀.const_mul (16^4)
  have h₁ : Tendsto (fun x => diagonal Z (16*x)*exp (-(16^4*(A x)))) atTop
      (𝓝 (N:ℝ)) := by simpa [Function.comp_def] using hl.mul (continuous_exp.continuousAt.tendsto.comp hi.neg)
  have h₂ : Tendsto (fun x => diagonal Z x * exp (16^4*(A x))) atTop
      (𝓝 (N:ℝ)) := by simpa [Function.comp_def] using hn.mul (continuous_exp.continuousAt.tendsto.comp hi)
  let δ : ℝ := 1/(2*10^18)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨s,hs⟩ := eventually_atTop.1 ((eventually_gt_atTop (1:ℝ)).and
    (he.and ((h₁.eventually (lt_mem_nhds (sub_lt_self _ hδ))).and
      (h₂.eventually (gt_mem_nhds (lt_add_of_pos_right _ hδ))))))
  refine ⟨s,zero_lt_one.trans (hs s le_rfl).1,?_⟩
  intro x hx t b c d ht hb hc hd
  obtain ⟨hx',hg',hl',hu'⟩ := hs x hx
  have hx0 := zero_lt_one.trans hx'
  obtain ⟨i,hi⟩ := h.cube x hx0
  have ha : 0 ≤ A x := by
    have hu := mul_le_mul_of_nonneg_left (hg' _ _ _ le_rfl le_rfl le_rfl i) hx0.le
    rw [show x*(x*x*x*(A x/x^4))=A x by field_simp] at hu
    exact (mul_nonneg hx0.le (neg_nonneg.mpr hi)).trans hu
  have hp := h.window hx0 hg' ha ht hb hc hd
  change |Z t b c d - N| ≤ δ
  exact abs_le.2 ⟨by linarith only [hl'.le.trans hp.1],by linarith only [hp.2.trans hu'.le]⟩


/-- A bound at the bottom of the spatial cube spectra suffices to
start the uniform band contraction. -/
theorem enter (ha : 0 < a) (ha' : a < 1/4)
    (hg : ∀ᶠ x in atTop, ∀ i, -x * E x x x i ≤ a / log x) :
    ∃ (N : ℕ) (s : ℝ), 0 < N ∧ 0 < s ∧ Close Z N s (1/(2*10^18)) := by
  have he : ∀ᶠ x in atTop, Ground E x (a/log x/x^4) := by
    filter_upwards [hg,eventually_gt_atTop 0] with x hx hx'
    refine h.rectangular hx' fun i => ?_
    apply le_of_mul_le_mul_left _ hx'
    rw [show x*(x^3*(a/log x/x^4))=a/log x by field_simp]
    linarith only [hx i]
  obtain ⟨N,hN,hn⟩ := h.integer ha ha' he
  have h₀ : Tendsto (fun x => a / log x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_atTop
  obtain ⟨s,hs,hh⟩ := h.close_of_limit hn h₀ he
  exact ⟨N,s,hN,hs,hh⟩

/-- The gap and the number of low states are chosen before the spatial size.
The large-size assumption is only a lower bound for energies on spatial cubes
and may be checked at the lowest energy when it is attained. -/
theorem logarithmic_test (ha : 0 < a) (ha' : a < 1/4)
    (hg : ∀ᶠ x in atTop, ∀ i, -x * E x x x i ≤ a / log x) :
    ∃ (N : ℕ) (s : ℝ), 0 < N ∧ 0 < s ∧
      ∀ t, s ≤ t → ∃ B : Set ι, B.Finite ∧ B.ncard = N ∧
        (∀ i ∈ B, (t * E t t t i)^2 ≤ exp (-(log 2 / (2*s))*t)) ∧
        (∀ i ∉ B, log 2 / (2*s) ≤ E t t t i) := by
  obtain ⟨N,s,hN,hs,hu⟩ := h.enter ha ha' hg
  refine ⟨N,s,hN,hs,?_⟩
  intro t ht
  have ht' := hs.trans_le ht
  exact spectral_gap h.spectral hs hu ht (E t t t)
    (fun _ _ => h.cut _ _ _ _ (by positivity) ht' ht' ht')

end Law
end Mettapedia.QuantumTheory.YangMills.TransferDefect.Band
