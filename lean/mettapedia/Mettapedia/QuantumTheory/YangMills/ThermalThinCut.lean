import Mettapedia.QuantumTheory.YangMills.ThermalCube
import Mettapedia.QuantumTheory.YangMills.VacuumBand

/-!
# A heat trace at growing aspect ratio

Measure on spatial cubes of side `h n²` at time `h n`, with the
lowest energy set to zero. A log heat trace below `c n / log n`
eventually for any `c < 1 / 24` suffices to obtain a uniform gap
above a finite band. The factor of `n` comes from convexity in
squared reciprocal length with one infinite period.
-/

set_option autoImplicit false
noncomputable section
open Real Set Filter Topology
namespace Mettapedia.QuantumTheory.YangMills.TransferDefect.Thermal

variable {p : Pressure} {r y h c : ℝ}

/-- The magnitude of the negative ground energy in units of inverse side. -/
def vacuum (p : Pressure) (y : ℝ) : ℝ := y ^ 4 * face p (1/y)

/-- Log heat trace after ground normalization at time `y / r`. -/
def relative (p : Pressure) (r y : ℝ) : ℝ :=
  y ^ 4 / r * (p (r/y) (1/y) (1/y) (1/y) - face p (1/y))

variable (hp : Regular p)
include hp

private theorem stretch_one {u b d : ℝ} (hu : 0 ≤ u) (hr : 1 ≤ r)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (hb' : b ≤ u) (hd' : d ≤ u) :
    r ^ 2 * (p u b d 0 - p b d 0 0) ≤ p (r*u) u u 0 := by
  have hr' := zero_lt_one.trans_le hr
  have h₀ : 0 ≤ p 0 b d 0 := hp.zero.ge.trans
    (hp.mono _ _ _ _ _ _ _ _ le_rfl le_rfl le_rfl le_rfl le_rfl hb hd le_rfl)
  have h₁ := hp.mono _ _ _ _ _ _ _ _ (mul_nonneg hr'.le hu) hb hd le_rfl
    le_rfl hb' hd' le_rfl
  have ht := (hp.square b d hb hd).2 (mem_Ici.mpr (sq_nonneg (r*u))) (mem_Ici.mpr le_rfl)
    (show 0 ≤ 1 / r^2 by positivity)
    (show 0 ≤ 1 - 1 / r^2 by
      exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr (one_le_pow₀ hr))) (by ring)
  rw [show (1/r^2) • (r*u)^2 + (1-1/r^2) • (0:ℝ) = u^2 by
    simp only [smul_eq_mul, mul_zero, add_zero]; field_simp] at ht
  simp only [sqrt_sq hu, sqrt_sq (mul_nonneg hr'.le hu), sqrt_zero, smul_eq_mul] at ht
  rw [← hp.cycle 0 b d]
  field_simp at ht
  linarith only [ht,h₀,h₁]

/-- At larger temperatures the absolute pressure controls all three
increments on the zero-temperature face. -/
theorem stretch {u : ℝ} (hu : 0 ≤ u) (hr : 1 ≤ r) :
    r ^ 2 * face p u ≤ 3 * p (r*u) u u u := by
  have h₀ := stretch_one hp hu hr le_rfl le_rfl hu hu
  have h₁ := stretch_one hp hu hr hu le_rfl le_rfl hu
  have h₂ := stretch_one hp hu hr hu hu le_rfl le_rfl
  have h₃ := hp.mono _ _ _ _ _ _ _ _ (mul_nonneg (zero_le_one.trans hr) hu)
    hu hu le_rfl le_rfl le_rfl le_rfl hu
  rw [hp.zero] at h₀
  unfold face
  linarith only [h₀,h₁,h₂,h₃]

theorem vacuum_le_relative (hy : 0 < y) (hr : 1 ≤ r) :
    (r/3 - 1/r) * vacuum p y ≤ relative p r y := by
  have ht := stretch hp (show 0 ≤ 1/y by positivity) hr
  rw [← mul_div_assoc, mul_one] at ht
  have hr' := zero_lt_one.trans_le hr
  unfold vacuum relative
  field_simp
  linarith only [ht]

private theorem vacuum_mono {x : ℝ} (hy : 0 < y) (hx : y ≤ x) :
    vacuum p x ≤ (x / y)^4 * vacuum p y := by
  have ht := one_div_le_one_div_of_le hy hx
  have hx' := hy.trans_le hx
  have hm := hp.mono _ _ _ _ _ _ _ _ (by positivity) (by positivity) (by positivity) le_rfl
    ht ht ht le_rfl
  unfold vacuum face
  rw [← mul_assoc, ← mul_pow, div_mul_cancel₀ _ hy.ne']
  exact mul_le_mul_of_nonneg_left hm (by positivity)

private def loss (h c n : ℝ) :=
  (1 + 1/n)^8 * (2 + log (4*h)/log n) * (3*c) / (1 - 3/n^2)

private lemma sample {n x : ℝ} (hh : 0 < h) (hn : 2 ≤ n) (hx : 1 < x)
    (h₁ : h*n^2 ≤ x) (h₂ : x ≤ h*(n+1)^2) (hc : 0 < c)
    (ht : relative p n (h*n^2) ≤ c*n/log n) :
    vacuum p x * log x ≤ loss h c n := by
  have hn' : 1 < n := by linarith
  have hn₀ : 0 < n := by linarith
  have hl := log_pos hn'
  have hv := (vacuum_le_relative hp (by positivity) hn'.le).trans ht
  have hs : 0 < n^2 - 3 := by nlinarith
  have hb : 0 < 1 - 3/n^2 := sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
  have hg : vacuum p (h*n^2) ≤ (3*c)/(1-3/n^2)/log n := by
    field_simp at hv ⊢
    linarith only [hv]
  have hi : x / (h*n^2) ≤ (1 + 1/n)^2 := by
    rw [div_le_iff₀ (by positivity)]
    exact h₂.trans_eq (by field_simp)
  have he : x ≤ (4*h)*n^2 :=
    h₂.trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (show n+1 ≤ 2*n by linarith) 2) hh.le).trans_eq (by ring))
  have hu := log_le_log (zero_lt_one.trans hx) he
  rw [log_mul (by positivity) (by positivity), log_pow] at hu
  push_cast at hu
  have ht' := (vacuum_mono hp (by positivity) h₁).trans
    (mul_le_mul_of_nonneg_left hg (by positivity))
  calc
    _ ≤ ((1 + 1/n)^2)^4 * (3*c/(1-3/n^2)/log n) * (log (4*h) + 2 * log n) := by
      have hh' := log_pos hx
      exact mul_le_mul (ht'.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (div_nonneg (zero_lt_one.trans hx).le (by positivity)) hi 4)
        (by positivity))) hu hh'.le (by positivity)
    _ = _ := by unfold loss; field_simp; ring

omit hp in
private lemma loss_limit (h c : ℝ) :
    Tendsto (fun n : ℕ => loss h c n) atTop (𝓝 (6*c)) := by
  have hu : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h₁ := ((hu.const_div_atTop 1).const_add 1).pow 8
  have h₂ := ((tendsto_log_atTop.comp hu).const_div_atTop (log (4*h))).const_add 2
  have h₃ := (hu.const_div_atTop 1).pow 2
  have h₄ := ((h₃.const_mul 3).const_sub 1)
  have hh := (((h₁.mul h₂).mul_const (3*c)).div h₄ (by norm_num))
  simpa [loss, Function.comp_def, div_pow, div_eq_mul_inv, Pi.div_def, Pi.mul_def, Pi.inv_def,
    show 2 * (3*c) = 6*c by ring, mul_assoc] using hh

/-- Only one box per integer is tested. The interpolation back to arbitrary
spatial sizes preserves the limiting coefficient `6*c`. -/
theorem thin_tail (hh : 0 < h) (hc : 0 < c)
    (test : ∀ᶠ n : ℕ in atTop, relative p n (h*n^2) ≤ c*n/log n)
    {a : ℝ} (ha : 6*c < a) :
    ∀ᶠ x in atTop, vacuum p x ≤ a / log x := by
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (test.and (((loss_limit h c).eventually (gt_mem_nhds ha)).and (eventually_ge_atTop 2)))
  filter_upwards [eventually_gt_atTop 1, eventually_ge_atTop (h * (N:ℝ)^2)] with x hx h'
  have hx' := zero_lt_one.trans hx
  let n := ⌊√(x/h)⌋₊
  have hn : N ≤ n := Nat.le_floor <| (le_sqrt (by positivity) (by positivity)).mpr
    ((le_div_iff₀ hh).mpr (by rwa [mul_comm]))
  obtain ⟨hh₀,hh₁,hn'⟩ := hN n hn
  have h₁ := (le_sqrt (by positivity) (by positivity)).mp (Nat.floor_le (sqrt_nonneg (x/h)))
  have h₂ := pow_le_pow_left₀ (sqrt_nonneg _) (Nat.lt_floor_add_one (√(x/h))).le 2
  rw [sq_sqrt (by positivity)] at h₂
  rw [le_div_iff₀ hh, mul_comm] at h₁
  rw [div_le_iff₀ hh, mul_comm] at h₂
  exact (le_div_iff₀ (log_pos hx)).mpr <|
    (sample hp hh (by exact_mod_cast hn' : 2 ≤ (n:ℝ)) hx h₁ h₂ hc hh₀).trans hh₁.le

/-- A growing allowance in the log thermal sum implies a gap independent
of spatial size. The pressure must give the stated lower bound for all
cube energies, with the same subtraction as the cyclic box law. -/
theorem thin_gap {ι : Type*} {Z : Band.Boxes} {E : Band.Energy ι}
    (law : Band.Law Z E) (ground : ∀ y, 0 < y → ∀ i, -y * E y y y i ≤ vacuum p y)
    (hh : 0 < h) (hc : 0 < c) (hc' : c < 1 / 24)
    (test : ∀ᶠ n : ℕ in atTop, relative p n (h*n^2) ≤ c*n/log n) :
    ∃ (N : ℕ) (s : ℝ), 0 < N ∧ 0 < s ∧
      ∀ t, s ≤ t → ∃ B : Set ι, B.Finite ∧ B.ncard = N ∧
        (∀ i ∈ B, (t * E t t t i)^2 ≤ exp (-(log 2 / (2*s))*t)) ∧
        (∀ i ∉ B, log 2 / (2*s) ≤ E t t t i) := by
  obtain ⟨a,ha,ha'⟩ := exists_between (show 6*c < 1/4 by linarith)
  apply law.logarithmic_test (by linarith : 0 < a) ha'
  filter_upwards [thin_tail hp hh hc test ha, eventually_gt_atTop 0] with y hy hy' i
  exact (ground y hy' i).trans hy

end Mettapedia.QuantumTheory.YangMills.TransferDefect.Thermal
