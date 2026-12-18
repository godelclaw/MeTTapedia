import Mettapedia.Analysis.CosineMoments
import Mettapedia.QuantumTheory.YangMills.WilsonCovariantWalk

/-!
# Magnetic dependence of the bulk covariant walk sum

Take exact returns of the four-dimensional walk on the cover. The magnetic
phase on each word is the signed area of its projection times the charge
and the plaquette angle. The resulting scalar determinant series and its
mass increments are smooth but fail to be analytic at zero. A single
square per side length suffices to obstruct every exponential area moment.

These are results on the infinite-volume scalar series. The vector spin
stencils and the limit from quantized periodic fields are separate issues.
-/

noncomputable section
set_option autoImplicit false

namespace Mettapedia.QuantumTheory.YangMills.WilsonMagneticWalk

open WilsonCovariantWalk (Dir)
open Mettapedia.Analysis.CosineMoments

abbrev Path := (n : ℕ) × (Fin n → Dir)

def speed (i : Fin 4) (s : Dir) : ℝ :=
  if s.1 = i then if s.2 then 1 else -1 else 0

def displacement (i : Fin 4) : List Dir → ℝ
  | [] => 0
  | s :: w => speed i s + displacement i w

/-- Each increment in the first coordinate contributes to the base
of all later increments in the second coordinate. -/
def area : List Dir → ℝ
  | [] => 0
  | s :: w => area w + speed 0 s * displacement 1 w

lemma displacement_append (i : Fin 4) (u v : List Dir) :
    displacement i (u ++ v) = displacement i u + displacement i v := by
  induction u with
  | nil => simp [displacement]
  | cons s u ih => simp [displacement, ih, add_assoc]

lemma area_append (u v : List Dir) :
    area (u ++ v) = area u + area v + displacement 0 u * displacement 1 v := by
  induction u with
  | nil => simp [area, displacement]
  | cons s u ih =>
    simp only [List.cons_append, area, displacement_append, ih, displacement]
    ring

lemma speed_bound (i : Fin 4) (s : Dir) : |speed i s| ≤ 1 := by
  unfold speed
  split_ifs <;> norm_num

lemma displacement_bound (i : Fin 4) (w : List Dir) :
    |displacement i w| ≤ w.length := by
  induction w with
  | nil => simp [displacement]
  | cons s w ih =>
    rw [displacement, List.length_cons, Nat.cast_add, Nat.cast_one, add_comm (w.length : ℝ)]
    exact (abs_add_le ..).trans (add_le_add (speed_bound i s) ih)

lemma area_bound (w : List Dir) : |area w| ≤ (w.length : ℝ)^2 := by
  induction w with
  | nil => simp [area]
  | cons s w ih =>
    rw [area, List.length_cons, Nat.cast_add, Nat.cast_one]
    have h := mul_le_mul (speed_bound 0 s) (displacement_bound 1 w) (abs_nonneg _) zero_le_one
    refine (abs_add_le ..).trans ?_
    rw [abs_mul]
    nlinarith [Nat.cast_nonneg (α := ℝ) w.length]

lemma straight (s : Dir) (n : ℕ) :
    (∀ i, displacement i (List.replicate n s) = n * speed i s) ∧
      area (List.replicate n s) = 0 := by
  induction n with
  | zero => simp [displacement, area]
  | succ n ih =>
    have h : speed 0 s * speed 1 s = 0 := by
      by_cases hs : s.1 = 0
      · simp [speed, hs]
      · simp [speed, hs]
    rw [List.replicate_succ]
    constructor
    · intro i
      rw [displacement, ih.1, Nat.cast_add, Nat.cast_one]
      ring
    · rw [area, ih.2, zero_add, ih.1, mul_left_comm, h, mul_zero]

def square (m : ℕ) : List Dir :=
  List.replicate m (0,true) ++ List.replicate m (1,true) ++
  List.replicate m (0,false) ++ List.replicate m (1,false)

lemma square_data (m : ℕ) :
    (square m).length = 4*m ∧ (∀ i, displacement i (square m) = 0) ∧
      area (square m) = (m : ℝ)^2 := by
  have hd (i : Fin 4) (s : Dir) := (straight s m).1 i
  have ha (s : Dir) := (straight s m).2
  refine ⟨by simp [square]; omega, ?_, ?_⟩
  · intro i
    simp only [square, displacement_append, hd, speed]
    split_ifs <;> norm_num at *
  · norm_num [square, area_append, displacement_append, hd, ha, speed]
    ring

def frequency (b : ℝ) (p : Path) := b * area (List.ofFn p.2)

/-- The coefficient function includes the charge multiplicity and all
step factors. The reciprocal length is zero on the empty word. -/
def weight (c : ℕ → ℝ) (p : Path) : ℝ :=
  if ∀ i, displacement i (List.ofFn p.2) = 0 then c p.1 / p.1 else 0

def bulk (c : ℕ → ℝ) (b B : ℝ) :=
  ∑' p : Path, weight c p * (1 - Real.cos (frequency b p * B))

variable {c : ℕ → ℝ} {a s d t : ℝ}

/-- Geometric upper and lower bounds on the weights per ordered word. -/
structure Geometric (c : ℕ → ℝ) (a s d t : ℝ) : Prop where
  positive : 0 < a
  base : 0 < s
  cap : 0 < d
  ratio : 0 < t
  small : 8*t < 1
  bound : ∀ n : ℕ, 0 < n → a*s^n ≤ c n ∧ c n ≤ d*t^n

variable (h : Geometric c a s d t)
include h

lemma weight_bounds (p : Path) : 0 ≤ weight c p ∧ weight c p ≤ d * t^p.1 := by
  have ha := h.positive
  have hs := h.base
  have hd := h.cap
  have ht := h.ratio
  rw [weight]
  split
  · by_cases hp : p.1 = 0
    · simp [hp, hd.le]
    have hn : 0 < p.1 := Nat.pos_of_ne_zero hp
    obtain ⟨hl,hu⟩ := h.bound p.1 hn
    have hc : 0 ≤ c p.1 := (by positivity : 0 ≤ a * s ^ p.1).trans hl
    have ho : (1:ℝ) ≤ p.1 := by exact_mod_cast hn
    exact ⟨by positivity, (div_le_self hc ho).trans hu⟩
  · exact ⟨le_rfl, by positivity⟩

theorem moments (b : ℝ) (k : ℕ) :
    Summable fun p => weight c p * |frequency b p|^k := by
  have hd := h.cap
  have ht := h.ratio
  refine (summable_sigma_of_nonneg
    (fun p => mul_nonneg (weight_bounds h p).1 (by positivity : 0 ≤ |frequency b p|^k))).mpr
      ⟨fun n => (hasSum_fintype _).summable, ?_⟩
  have h8 : ‖8*t‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos (by positivity)]; exact h.small
  have hs := (summable_pow_mul_geometric_of_norm_lt_one (2*k) h8).mul_left (d * |b|^k)
  refine Summable.of_nonneg_of_le (fun n => tsum_nonneg fun i =>
    mul_nonneg (weight_bounds h _).1 (by positivity)) ?_ hs
  intro n
  rw [tsum_fintype]
  calc
    _ ≤ ∑ _w : Fin n → Dir, d * t^n * (|b| * (n:ℝ)^2)^k := by
      refine Finset.sum_le_sum fun w _ => mul_le_mul (weight_bounds h _).2
        (pow_le_pow_left₀ (abs_nonneg _) ?_ _) (by positivity) (by positivity)
      simp only [frequency, abs_mul]
      exact mul_le_mul_of_nonneg_left (by simpa using area_bound (List.ofFn w)) (abs_nonneg b)
    _ = _ := by
      have hc : Fintype.card Dir = 8 := by simp [Dir]
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun, hc,
        Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, mul_pow, pow_mul]
      ring

lemma weight_sum : Summable (weight c) := by
  simpa only [pow_zero, mul_one] using moments h 1 0

lemma bulk_eq (b : ℝ) :
    bulk c b = (fun _ => ∑' p, weight c p) - transform (weight c) (frequency b) := by
  ext B
  have hc : Summable fun p => weight c p * Real.cos (frequency b p * B) := by
    refine Summable.of_norm_bounded (weight_sum h) ?_
    intro p
    have hp := (weight_bounds h p).1
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
    exact mul_le_of_le_one_right hp (Real.abs_cos_le_one _)
  rw [Pi.sub_apply, transform, ← (weight_sum h).tsum_sub hc]
  simp [bulk, mul_sub]

theorem smooth_bulk (b : ℝ) : ContDiff ℝ (↑(⊤ : ENat)) (bulk c b) := by
  rw [bulk_eq h]
  exact contDiff_const.sub (smooth (fun p => (weight_bounds h p).1) (moments h b))

private lemma square_large {b r : ℝ} (hb : 0 < b) (hr : 0 < r) (M : ℝ) :
    ∃ p, M < weight c p * Real.exp (|frequency b p| * r) := by
  have ha := h.positive
  have hs := h.base
  obtain ⟨m, hm⟩ := exists_nat_gt (max (0:ℝ) (max (4*M/a) (4/(s^4*(b*r)))))
  obtain ⟨hm0, hm'⟩ := max_lt_iff.mp hm
  obtain ⟨hmM,hmt⟩ := max_lt_iff.mp hm'
  have hmpos : 0 < m := by exact_mod_cast hm0
  have h4 : 4 ≤ s^4 * Real.exp (m * (b*r)) := by
    calc
      (4:ℝ) ≤ m * (s^4 * (b*r)) := ((div_lt_iff₀ (by positivity)).mp hmt).le
      _ = s^4 * (m * (b*r)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by linarith [Real.add_one_le_exp (m * (b*r))]) (by positivity)
  have hc : (m:ℝ)^2 ≤ s^(4*m) * Real.exp (b * (m:ℝ)^2 * r) := by
    have hm2 : (m:ℝ) ≤ 2^m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
    calc
      (m:ℝ)^2 ≤ (2^m)^2 := by gcongr
      _ = 4^m := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
      _ ≤ (s^4 * Real.exp (m * (b*r)))^m := by gcongr
      _ = _ := by
        rw [mul_pow, ← pow_mul, ← Real.exp_nat_mul]
        congr 2
        ring
  obtain ⟨hl,hd,hq⟩ := square_data m
  refine ⟨⟨(square m).length,(square m).get⟩, ?_⟩
  simp only [weight, frequency, List.ofFn_get, hq]
  rw [ite_eq_left hd, hl, abs_of_pos (show 0 < b * (m:ℝ)^2 by positivity)]
  rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
  calc
    M * ((↑(4*m) : ℝ)) < a * (m:ℝ)^2 := by
      push_cast
      have hh := (div_lt_iff₀ ha).mp hmM
      nlinarith [mul_lt_mul_of_pos_right hh hm0]
    _ ≤ a * (s^(4*m) * Real.exp (b * (m:ℝ)^2 * r)) :=
      mul_le_mul_of_nonneg_left hc ha.le
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h.bound _ (by positivity)).1 (Real.exp_pos _).le

theorem not_analytic_bulk {b : ℝ} (hb : 0 < b) : ¬ AnalyticAt ℝ (bulk c b) 0 := by
  intro ha
  have ht : AnalyticAt ℝ (transform (weight c) (frequency b)) 0 := by
    rw [bulk_eq h] at ha
    simpa using (analyticAt_const (v := ∑' p, weight c p)).sub ha
  obtain ⟨r,hr,hs⟩ := exponential_moment (fun p => (weight_bounds h p).1) (moments h b) ht
  obtain ⟨p,hp⟩ := square_large h hb hr (∑' q, weight c q * Real.exp (|frequency b q| * r))
  exact hp.not_ge (hs.le_tsum p fun q _ =>
    mul_nonneg (weight_bounds h q).1 (Real.exp_pos _).le)

lemma bulk_summable (b B : ℝ) :
    Summable fun p => weight c p * (1 - Real.cos (frequency b p * B)) := by
  refine Summable.of_norm_bounded ((weight_sum h).mul_right 2) ?_
  intro p
  have hp := (weight_bounds h p).1
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
    (by rw [abs_one]; linarith [Real.abs_cos_le_one (frequency b p * B)])) hp

omit h

/-- Multiplicity and magnetic charge are 4 and 1 for the fundamental
real representation, 2 and 2 for the adjoint. -/
def scalar (d b κ : ℝ) := bulk (fun n => d * ((8 + κ)⁻¹)^n) b

lemma scalar_weights {κ : ℝ} (hd : 0 < d) (hκ : 0 < κ) :
    Geometric (fun n => d * ((8 + κ)⁻¹)^n) d (8 + κ)⁻¹ d (8 + κ)⁻¹ := by
  refine ⟨hd, by positivity, hd, by positivity, ?_, fun _ _ => ⟨le_rfl, le_rfl⟩⟩
  rw [← div_eq_mul_inv, div_lt_one (by positivity)]
  linarith

theorem scalar_regular {κ b : ℝ} (hd : 0 < d) (hb : 0 < b) (hκ : 0 < κ) :
    ContDiff ℝ (↑(⊤ : ENat)) (scalar d b κ) ∧ ¬ AnalyticAt ℝ (scalar d b κ) 0 :=
  ⟨smooth_bulk (scalar_weights hd hκ) b, not_analytic_bulk (scalar_weights hd hκ) hb⟩

theorem increment_regular {κ κ' b : ℝ} (hd : 0 < d) (hb : 0 < b)
    (hκ' : 0 < κ') (hlt : κ' < κ) :
    ContDiff ℝ (↑(⊤ : ENat)) (scalar d b κ' - scalar d b κ) ∧
      ¬ AnalyticAt ℝ (scalar d b κ' - scalar d b κ) 0 := by
  have hκ := hκ'.trans hlt
  let t := (8 + κ')⁻¹
  let s := (8 + κ)⁻¹
  have ht : 0 < t := by unfold t; positivity
  have hs : 0 < s := by unfold s; positivity
  have hst : s < t := by
    unfold s t
    exact (inv_lt_inv₀ (by positivity) (by positivity)).mpr (by linarith)
  have hc : s / t < 1 := (div_lt_one ht).mpr hst
  let c : ℕ → ℝ := fun n => d * t^n - d * s^n
  have hg : Geometric c (d*(1-s/t)) t d t := by
    refine ⟨mul_pos hd (sub_pos.mpr hc), ht, hd, ht, (scalar_weights hd hκ').small, ?_⟩
    intro n hn
    have hu := pow_le_pow_of_le_one (div_pos hs ht).le hc.le hn
    rw [pow_one, div_pow] at hu
    have hv := (div_le_iff₀ (pow_pos ht n)).mp hu
    unfold c
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left hv hd.le]
    · exact sub_le_self _ (by positivity)
  have heq : scalar d b κ' - scalar d b κ = bulk c b := by
    ext B
    rw [Pi.sub_apply, scalar, scalar, bulk, bulk, bulk,
      ← (bulk_summable (scalar_weights hd hκ') b B).tsum_sub
        (bulk_summable (scalar_weights hd hκ) b B)]
    refine tsum_congr fun p => ?_
    simp only [weight, c, t, s]
    split <;> ring
  rw [heq]
  exact ⟨smooth_bulk hg b, not_analytic_bulk hg hb⟩

end Mettapedia.QuantumTheory.YangMills.WilsonMagneticWalk
