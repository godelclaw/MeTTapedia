import Mettapedia.QuantumTheory.YangMills.TransferEntropy

/-!
# A comparison between translations and changes of time period

The two-period balanced cost is a log ratio at equal four-volume.
When the change of cycles identifies the balanced box with the
half-shifted one, it is minus the log of the thermal parity mean.
The comparison uses three shapes and an arbitrary fixed lag.
-/

set_option autoImplicit false
noncomputable section
open Real Set Filter Topology

namespace Mettapedia.QuantumTheory.YangMills.TransferDefect.Band

/-- Minus the log of the affinity of the two thermal distributions
with inverse temperatures x and 2x. -/
def timeDeficit (Z : Boxes) (x b c d : ℝ) :=
  (log (Z x b c d) + log (Z (2*x) b c d))/2 - log (Z (3*x/2) b c d)

/-- Replace lengths x and 2x by equal lengths of the same product. -/
def balanceCost (Z : Boxes) (x c d : ℝ) :=
  max (log (Z (2*x) x c d) - log (Z (√2*x) (√2*x) c d)) 0

def timeLoss (Z : Boxes) (x : ℝ) :=
  timeDeficit Z x (2*x) x x + timeDeficit Z x (2*x) (2*x) x +
    timeDeficit Z x (2*x) (2*x) (2*x)

def shiftLoss (Z : Boxes) (x : ℝ) :=
  balanceCost Z x x x + balanceCost Z x (2*x) x + balanceCost Z x (2*x) (2*x)

namespace Law

variable {ι : Type*} {Z : Boxes} {E : Energy ι}
variable (h : Law Z E) {x b c d : ℝ}
include h

theorem timeDeficit_nonneg (hx : 0 < x) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    0 ≤ timeDeficit Z x b c d := by
  have hh := (h.convex_log.cut _ _ _ hb hc hd).2 (show x ∈ Ioi (0:ℝ) from hx)
    (show 2*x ∈ Ioi (0:ℝ) from mul_pos (by norm_num : (0 : ℝ) < 2) hx)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, logBox, show 1/2*x+1/2*(2*x)=3*x/2 by ring] at hh
  unfold timeDeficit
  linarith only [hh]

omit h in
private lemma weights : 0 < √2-1 ∧ 0 < 3-2*√2 := by
  have hh := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hn := Real.sqrt_nonneg 2
  constructor <;> nlinarith

private lemma first_time (hx : 0 < x) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    log (Z (√2*x) b c d) ≤ (2-√2)*log (Z x b c d) + (√2-1)*log (Z (2*x) b c d)
      - 2*(√2-1)*timeDeficit Z x b c d := by
  have hh := (h.convex_log.cut _ _ _ hb hc hd).2 (show x ∈ Ioi (0:ℝ) from hx)
    (show 3*x/2 ∈ Ioi (0:ℝ) from (by positivity : 0 < 3*x/2))
    weights.2.le (show (0:ℝ) ≤ 2*(√2-1) by linarith [weights.1]) (by ring)
  simp only [smul_eq_mul, logBox, show (3-2*√2)*x+2*(√2-1)*(3*x/2)=√2*x by ring] at hh
  unfold timeDeficit
  linarith only [hh]

omit h in
private lemma rectangle {A B C J K Y X₀ X₁ : ℝ}
    (h₀ : X₀ ≤ (2-√2)*A+(√2-1)*B - 2*(√2-1)*J)
    (h₁ : X₁ ≤ (2-√2)*B+(√2-1)*C - 2*(√2-1)*K)
    (hy : Y ≤ (2-√2)*X₀ + (√2-1)*X₁) :
    3*B-2*A-C + 2*√2*J + 2*K ≤ (3+2*√2)*max (B-Y) 0 := by
  have hh := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have ha := weights.1.le
  have hu : 0 ≤ 2-√2 := by linarith [weights.2]
  have hm := hy.trans (add_le_add (mul_le_mul_of_nonneg_left h₀ hu)
    (mul_le_mul_of_nonneg_left h₁ ha))
  have he : B - ((2-√2)*((2-√2)*A+(√2-1)*B - 2*(√2-1)*J)
       + (√2-1)*((2-√2)*B+(√2-1)*C - 2*(√2-1)*K)) =
      (3-2*√2)*(3*B-2*A-C + 2*√2*J + 2*K) := by
    ring_nf
    rw [hh]
    ring
  apply le_of_mul_le_mul_left _ weights.2
  rw [← he, ← mul_assoc,show (3-2*√2)*(3+2*√2)=1 by nlinarith only [hh],one_mul]
  exact (sub_le_sub_left hm _).trans (le_max_left ..)

variable (hs : ∀ a b c d, Z a b c d = Z b a c d)
include hs

theorem two_period (hx : 0 < x) (hc : 0 < c) (hd : 0 < d) :
    3*log (Z (2*x) x c d) - 2*log (Z x x c d) - log (Z (2*x) (2*x) c d)
      + 2*√2*timeDeficit Z x x c d + 2*timeDeficit Z x (2*x) c d ≤
        (3+2*√2)*balanceCost Z x c d := by
  have hx' : 0 < 2*x := by positivity
  have h₀ := h.first_time hx hx hc hd
  have h₁ := h.first_time hx hx' hc hd
  rw [hs x (2*x)] at h₁
  have hp : 0 < √2*x := by positivity
  have hm := (h.convex_log.cut _ _ _ hp hc hd).2 (show x ∈ Ioi (0:ℝ) from hx)
    (show 2*x ∈ Ioi (0:ℝ) from hx') (show 0 ≤ 2-√2 by linarith [weights.2])
    weights.1.le (by ring)
  simp only [smul_eq_mul, logBox, show (2-√2)*x+(√2-1)*(2*x) = √2*x by ring] at hm
  rw [hs x (√2*x), hs (2*x) (√2*x)] at hm
  exact rectangle h₀ h₁ hm


omit hs in
private theorem final_time (hx : 0 < x) :
    cubeEntropy Z (2*x) + 4*timeDeficit Z x (2*x) (2*x) (2*x) ≤
      2*log (Z x (2*x) (2*x) (2*x)) - log (diagonal Z (2*x)) := by
  have hx' : 0 < 2*x := by positivity
  have hh := (h.convex_log.cut _ _ _ hx' hx' hx').2
    (show 3*x/2 ∈ Ioi (0:ℝ) from (by positivity : 0 < 3*x/2))
    (show 2*(2*x) ∈ Ioi (0:ℝ) from (by positivity : 0 < 2*(2*x)))
    (show (0:ℝ) ≤ 4/5 by norm_num) (show (0:ℝ) ≤ 1/5 by norm_num) (by norm_num)
  simp only [smul_eq_mul, logBox, show 4/5*(3*x/2)+1/5*(2*(2*x))=2*x by ring] at hh
  unfold cubeEntropy diagonal timeDeficit
  linarith only [hh]

private lemma skip (a b c d : ℝ) : Z a b c d = Z a c b d := by
  rw [h.rotate, hs b c, ← h.rotate a]

private lemma slide (a b c d : ℝ) : timeDeficit Z a b c d = timeDeficit Z a c d b := by
  have hh (t) : Z t b c d = Z t c d b := by
    rw [hs t b, h.rotate b]
  simp only [timeDeficit,hh]

theorem balance (hx : 0 < x) :
    entropyRise Z x ≤ (3+2*√2)*shiftLoss Z x ∧
    2*(1+√2)*timeLoss Z x ≤ cubeEntropy Z x + (3+2*√2)*shiftLoss Z x -
      cubeEntropy Z (2*x) := by
  have hx' : 0 < 2*x := by positivity
  have h₀ := h.two_period hs hx hx hx
  have h₁ := h.two_period hs hx hx' hx
  have h₂ := h.two_period hs hx hx' hx'
  have r₁ : Z x x (2*x) x = Z (2*x) x x x :=
    (h.rotate ..).trans (h.rotate ..)
  have r₂ : Z x x (2*x) (2*x) = Z (2*x) (2*x) x x :=
    (h.rotate ..).trans (h.rotate ..)
  rw [h.skip hs (2*x) x (2*x) x, r₁, ← h.rotate x (2*x) (2*x) (2*x),
    h.slide hs x x (2*x) x] at h₁
  rw [r₂, h.rotate (2*x) x (2*x) (2*x), h.slide hs x x (2*x) (2*x)] at h₂
  have j₀ := h.timeDeficit_nonneg hx hx hx hx
  have j₁ := h.timeDeficit_nonneg hx hx' hx hx
  have j₂ := h.timeDeficit_nonneg hx hx' hx' hx
  have j₃ := h.timeDeficit_nonneg hx hx' hx' hx'
  have hq : 0 ≤ 2*√2 := by positivity
  have h₃ := h.final_time hx
  unfold diagonal at h₃
  constructor
  · unfold entropyRise shiftLoss diagonal
    dsimp only
    rw [mul_add,mul_add]
    have hn (a b) : 0 ≤ (3+2*√2)*balanceCost Z x a b := by
      unfold balanceCost
      positivity
    refine add_le_add (add_le_add (max_le ?_ (hn x x)) (max_le ?_ (hn (2*x) x)))
      (max_le ?_ (hn (2*x) (2*x)))
    · linarith only [h₀,mul_nonneg hq j₀,j₁]
    · linarith only [h₁,mul_nonneg hq j₁,j₂]
    · linarith only [h₂,mul_nonneg hq j₂,j₃]
  · have hh : cubeEntropy Z x = 2*log (Z x x x x) - log (Z (2*x) x x x) := rfl
    unfold timeLoss shiftLoss
    linarith only [hh,h₀,h₁,h₂,h₃,mul_nonneg hq j₀,
      mul_nonneg (show 0 ≤ 4-2*√2 by linarith [weights.2]) j₃]


/-- The factor, delay and grid are fixed before the large sizes.
The log cost for the balanced period changes is compared with twice
the time deficit. Any positive excess only has to be summable. -/
theorem parity_gap (hx : 0 < x)
    (hv : Tendsto (fun n : ℕ => log (diagonal Z (2^n*x)) / 16^n) atTop (𝓝 0))
    {l : ℕ} {a : ℝ} (ha : 0 ≤ a) (ha' : a < √2-1)
    (hp : Summable (fun n : ℕ => max (shiftLoss Z (2^(n+l)*x) -
      2*a*timeLoss Z (2^n*x)) 0)) :
    ∃ (N : ℕ) (s : ℝ), 0 < N ∧ 0 < s ∧
      ∀ t, s ≤ t → ∃ A : Set ι, A.Finite ∧ A.ncard = N ∧
        (∀ i ∈ A, (t * E t t t i)^2 ≤ exp (-(log 2 / (2*s))*t)) ∧
        (∀ i ∉ A, log 2 / (2*s) ≤ E t t t i) := by
  let y (n : ℕ) := 2^n*x
  let H n := cubeEntropy Z (y n)
  let D n := (3+2*√2)*shiftLoss Z (y n)
  let q := a*(1+√2)
  have hy (n) : 0 < y n := by unfold y; positivity
  have hh (n) : 0 ≤ H n := h.cubeEntropy_nonneg (hy n)
  have hd (n) : 0 ≤ D n := by
    unfold D shiftLoss balanceCost
    positivity
  have hq : 0 ≤ q := by unfold q; positivity
  have hq' : q < 1 := by
    unfold q
    apply (mul_lt_mul_of_pos_right ha' (by positivity : 0 < 1+√2)).trans_eq
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  refine h.entropy_gap hx hv (D := D) (fun n => (h.balance hs (hy n)).1)
    (Entropy.absorb (l := l) hh hd hq hq' ?_)
  refine (hp.mul_left (3+2*√2)).of_nonneg_of_le (fun n => le_max_right ..) fun n => ?_
  have hb := (h.balance hs (hy n)).2
  rw [show 2*y n = y (n+1) by unfold y; ring] at hb
  have hi := mul_le_mul_of_nonneg_left hb hq
  have he : q*(2*(1+√2)*timeLoss Z (y n)) = (3+2*√2)*(2*a*timeLoss Z (y n)) := by
    unfold q
    ring_nf
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring
  rw [he] at hi
  refine max_le ?_ (by positivity)
  have hu := mul_le_mul_of_nonneg_left
    (le_max_left (shiftLoss Z (y (n+l)) - 2*a*timeLoss Z (y n)) 0)
    (show 0 ≤ 3+2*√2 by positivity)
  change D (n+l) - q * (H n + D n - H (n+1)) ≤
    (3+2*√2)*max (shiftLoss Z (y (n+l)) - 2*a*timeLoss Z (y n)) 0
  unfold D H
  linarith only [hu,hi]

end Law

/-- Conversion from the odd-sector probability and the loss of affinity
to the log costs in the spectral test. Finite initial costs are arbitrary. -/
theorem probability_excess {D J : ℕ → ℝ} {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1/2)
    (hs : Summable (fun n => max ((1-exp (-D n))/2 - a*(1-exp (-J n))) 0)) :
    Summable (fun n => max (D n - 2*a*J n) 0) := by
  let δ n := max ((1-exp (-D n))/2 - a*(1-exp (-J n))) 0
  have hp (n) : 0 ≤ δ n := le_max_right ..
  have hr : 0 < 1-2*a := by linarith
  obtain ⟨k,hk⟩ := eventually_atTop.1
    (hs.tendsto_atTop_zero.eventually (gt_mem_nhds (show 0 < (1-2*a)/4 by positivity)))
  rw [← summable_nat_add_iff k]
  have hh : Summable (fun n => δ (n+k)) := (summable_nat_add_iff k).mpr hs
  refine (hh.mul_left (4/(1-2*a))).of_nonneg_of_le (fun i => le_max_right ..) fun n => ?_
  generalize he : n+k = i
  have hd : δ i < (1-2*a)/4 := hk i (he ▸ Nat.le_add_left k n)
  have he' : (1-exp (-D i))/2 - a*(1-exp (-J i)) ≤ δ i := le_max_left ..
  have hl : (1-2*a)/2 ≤ exp (-D i) := by
    linarith only [he',hd,mul_nonneg ha (exp_pos (-J i)).le]
  have hu := convexOn_exp.2 (mem_univ (-J i)) (mem_univ 0)
    (show 0 ≤ 2*a by positivity) hr.le (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, exp_zero] at hu
  have hb : (D i - 2*a*J i)*exp (-D i) ≤ 2*δ i := by
    have h₀ := mul_le_mul_of_nonneg_right (add_one_le_exp (D i-2*a*J i)) (exp_pos (-D i)).le
    rw [← exp_add, show D i-2*a*J i + -D i = 2*a*(-J i) by ring] at h₀
    linarith only [h₀,he',hu]
  apply max_le _ (mul_nonneg (by positivity) (hp i))
  rw [div_mul_eq_mul_div, le_div_iff₀ hr]
  by_cases hg : 0 ≤ D i-2*a*J i
  · linarith only [hb,mul_le_mul_of_nonneg_left hl hg]
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hg) hr.le).trans
      (mul_nonneg (by norm_num) (hp i))

end Mettapedia.QuantumTheory.YangMills.TransferDefect.Band
