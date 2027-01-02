import Mettapedia.QuantumTheory.YangMills.CenteredWords
import Mettapedia.QuantumTheory.YangMills.WilsonCenteredPaths
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedLinearization
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedKernel
import Mettapedia.QuantumTheory.YangMills.WilsonKernelTransport

/-!
# Normalized centered Wilson integration

Use probability Haar measure on every retained link. The mean is over
all translated straight crossings with common endpoints and all orders
of the signed connectors. Inverting an oriented link conjugates the mean
as a quaternion, including when the mean is zero.
-/

noncomputable section
set_option autoImplicit false

open MeasureTheory Finset
open scoped Quaternion Classical

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock

open CenteredConnectors CenteredWords
open WilsonPathDispersion (Letter Word back)
open V14HypercubicFDCensus (Hypercubic4)
open SU2WilsonBlockPilot (SU2)
open SU2WilsonCoordinates SU2WilsonAveragedKernel

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]

@[fun_prop] theorem continuous_run (e : Axis → X) (x : X) (w : Word) :
    Continuous (fun U : Field X SU2 => run e U x w) := by
  induction w generalizing x with
  | nil => exact continuous_const
  | cons a w ih =>
    rw [show (fun U : Field X SU2 => run e U x (a::w)) =
      (fun U => read e U x a * run e U (x+delta e a) w) from rfl]
    refine Continuous.mul ?_ (ih _)
    rcases a with ⟨i,_|_⟩ <;> simp [CenteredWords.read] <;> fun_prop

@[fun_prop] theorem continuous_path (e : Axis → X) (k : ℕ) (x : X) (a : Letter)
    (p : Choice) : Continuous (fun U : Field X SU2 => path e k U x a p) := by
  unfold path
  fun_prop

def mean (e : Axis → X) (k : ℕ) (U : Field X SU2) (x : X) (a : Letter) : ℍ :=
  WilsonCenteredPaths.average k fun p => quaternion (path e k U x a p)

@[fun_prop] theorem continuous_mean (e : Axis → X) (k : ℕ) (x : X) (a : Letter) :
    Continuous (fun U : Field X SU2 => mean e k U x a) := by
  unfold mean WilsonCenteredPaths.average
  fun_prop

theorem norm_mean_le (e : Axis → X) (k : ℕ) (U : Field X SU2) (x : X) (a : Letter) :
    ‖mean e k U x a‖ ≤ 1 := by
  have hp : (0:ℝ) < #(paths k) := by rw [paths_card]; positivity
  unfold mean WilsonCenteredPaths.average
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_le_iff₀ hp]
  exact (norm_sum_le _ _).trans (by simp)

theorem mean_gauge (e : Axis → X) (k : ℕ) (g : X → SU2)
    (U : Field X SU2) (x : X) (a : Letter) :
    mean e k (gauge e g U) x a = frame (g x) (g (x + vector e k a)) (mean e k U x a) := by
  simp only [mean, WilsonCenteredPaths.average, path_gauge, map_smul, map_sum,
    frame_quaternion]

theorem mean_back (e : Axis → X) (k : ℕ) (U : Field X SU2) (x : X) (a : Letter) :
    mean e k U (x + vector e k a) (back a) = star (mean e k U x a) := by
  simp only [mean, WilsonCenteredPaths.average, path_back,
    SU2WilsonAveragedLinearization.quaternion_inv_star, Quaternion.star_smul, star_sum]

theorem mean_pull {e : Axis → X} {f : Axis → Y} {h : Hypercubic4} {T : X → Y}
    (ht : Respects h e f T) (k : ℕ) (U : Field Y SU2) (x : X) (a : Letter) :
    mean e k (pull h f T U) x a = mean f k U (T x) (letter h a) := by
  unfold mean WilsonCenteredPaths.average
  refine congrArg (fun z : ℍ => (#(paths k) : ℝ)⁻¹ • z) ?_
  apply sum_equiv (choices h) (mem_paths h k)
  intro p _
  rw [ht.path_map]
  rfl

theorem weight_star (s : ℝ) (q : ℍ) (v : SU2) :
    weight s (star q) v⁻¹ = weight s q v := by
  have he : pairing v⁻¹ (star q) = pairing v q := by
    rw [pairing_eq_re, SU2WilsonAveragedLinearization.quaternion_inv_star, star_star,
        pairing_eq_re]
    simp
  simp only [weight, ContinuousMap.coe_mk, he]

local instance : (volume : Measure SU2).IsInvInvariant where
  inv_eq_self := by
    let _ : IsProbabilityMeasure (volume : Measure SU2).inv :=
      ⟨by simp [Measure.inv_def, Measure.map_apply measurable_inv]⟩
    have h := Measure.isMulInvariant_eq_smul_of_compactSpace ((volume : Measure SU2).inv) volume
    have hm := congrArg (fun μ : Measure SU2 => μ Set.univ) h
    simp only [measure_univ, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, mul_one] at hm
    norm_cast at hm
    change (1:NNReal) = ((volume : Measure SU2).inv).haarScalarFactor volume at hm
    rw [h, ← hm, one_smul]

theorem rho_star (s : ℝ) (q : ℍ) (v : SU2) :
    rho s (star q) v⁻¹ = rho s q v := by
  have he : Z s (star q) = Z s q := by
    rw [Z, ← integral_inv_eq_self (weight s (star q)) volume, Z]
    simp_rw [weight_star]
  rw [rho, weight_star, he]
  rfl

/-- The anchor takes one retained step to an entire crossing. -/
structure Block (X Y : Type) [AddCommGroup X] [AddCommGroup Y] where
  k : ℕ
  coarse : Axis → X
  fine : Axis → Y
  anchor : X → Y
  step : ∀ x i, anchor (x + coarse i) = anchor x + vector fine k (i,false)

namespace Block

variable (B : Block X Y)

theorem prev (x : X) (i : Axis) :
    B.anchor (x - B.coarse i) + vector B.fine B.k (i,false) = B.anchor x := by
  rw [← B.step, sub_add_cancel]

def center (U : Field Y SU2) (l : X × Axis) : ℍ :=
  mean B.fine B.k U (B.anchor l.1) (l.2,false)

theorem center_gauge (g : Y → SU2) (U : Field Y SU2) (l : X × Axis) :
    B.center (gauge B.fine g U) l =
      frame (g (B.anchor l.1)) (g (B.anchor (l.1 + B.coarse l.2))) (B.center U l) := by
  rw [center, mean_gauge, B.step]
  rfl

theorem reversed (U : Field Y SU2) (x : X) (i : Axis) :
    mean B.fine B.k U (B.anchor x) (i,true) = star (B.center U (x-B.coarse i,i)) := by
  have hh := mean_back B.fine B.k U (B.anchor (x-B.coarse i)) (i,false)
  rw [B.prev] at hh
  exact hh

variable [Fintype X]

def density (s : ℝ) : C(Field X SU2 × Field Y SU2, ℝ) :=
  ⟨fun p => ∏ l, rho s (B.center p.2 l) (p.1 l), by
    have hc (l : X × Axis) : Continuous (fun p : Field X SU2 × Field Y SU2 =>
        rho s (B.center p.2 l) (p.1 l)) := by
      have hm : Continuous (fun p : Field X SU2 × Field Y SU2 => B.center p.2 l) :=
        (continuous_mean B.fine B.k (B.anchor l.1) (l.2,false)).comp continuous_snd
      have hu : Continuous (fun p : Field X SU2 × Field Y SU2 => p.1 l) :=
        (continuous_apply l).comp continuous_fst
      have h := continuous_rho.comp (((continuous_const (y := s)).prodMk hm).prodMk hu)
      exact h
    have h := continuous_finsetProd (Finset.univ : Finset (X × Axis)) fun l _ => hc l
    exact h⟩

theorem density_pos (s : ℝ) (p : Field X SU2 × Field Y SU2) :
    0 < B.density s p := prod_pos fun _ _ => rho_pos _ _ _

theorem normalized (s : ℝ) (U : Field Y SU2) :
    (∫ V, B.density s (V,U)) = 1 := by
  change (∫ V : Field X SU2, ∏ l, rho s (B.center U l) (V l)) = 1
  rw [volume_pi, integral_fintype_prod_eq_prod (μ := fun _ : X × Axis => (volume : Measure SU2))]
  simp only [integral_rho, prod_const_one]

theorem density_gauge (s : ℝ) (g : Y → SU2) (U : Field Y SU2) (V : Field X SU2) :
    B.density s (gauge B.coarse (g ∘ B.anchor) V, gauge B.fine g U) = B.density s (V,U) := by
  refine prod_congr rfl fun l _ => ?_
  rw [B.center_gauge]
  exact rho_frame s _ _ (V l) (B.center U l)

/-- Reorient an entire set of positive links, including the shift of
the base point when a step reverses. -/
def links {X' : Type} [AddCommGroup X'] (h : Hypercubic4) (f : Axis → X') (T : X ≃ X') :
    X × Axis ≃ X' × Axis where
  toFun l := (if h.reflected l.2 then T l.1 - f (h.perm l.2) else T l.1, h.perm l.2)
  invFun l := (T.symm (if h.reflected (h.perm.symm l.2) then l.1 + f l.2 else l.1),
    h.perm.symm l.2)
  left_inv := by
    rintro ⟨x,i⟩
    cases hh : h.reflected i <;> simp [hh]
  right_inv := by
    rintro ⟨x,i⟩
    cases hh : h.reflected (h.perm.symm i) <;> simp [hh]

theorem density_pull {X' Y' : Type} [AddCommGroup X'] [AddCommGroup Y'] [Fintype X']
    (B' : Block X' Y') (hk : B.k = B'.k) (s : ℝ)
    (h : Hypercubic4) (T : X ≃ X') (S : Y → Y')
    (hs : Respects h B.fine B'.fine S) (ha : ∀ x, S (B.anchor x) = B'.anchor (T x))
    (U : Field Y' SU2) (V : Field X' SU2) :
    B.density s (pull h B'.coarse T V, pull h B'.fine S U) = B'.density s (V,U) := by
  refine prod_equiv (links h B'.coarse T) (fun _ => by simp) ?_
  rintro ⟨x,i⟩ _
  change rho s (mean B.fine B.k (pull h B'.fine S U) (B.anchor x) (i,false))
    (CenteredWords.read B'.coarse V (T x) (letter h (i,false))) = _
  rw [mean_pull hs, hk, ha]
  cases hh : h.reflected i
  · simp [letter, hh, links, center, CenteredWords.read]
  · simp only [letter, Bool.false_xor, hh, CenteredWords.read, ite_true]
    rw [B'.reversed, rho_star]
    simp [links, hh]

variable [Fintype Y]

/-- Constructor for the exact generated law, marked expectations and
conditional covariances of WilsonKernelTransport. -/
def kernel (s : ℝ) :
    WilsonKernelTransport.Kernel (X := Field Y SU2) (volume : Measure (Field X SU2)) where
  density := B.density s
  positive := B.density_pos s
  normalized := B.normalized s

end Block
omit [AddCommGroup X] in
theorem preserving_pull [Fintype X] [Fintype Y] (h : Hypercubic4) (f : Axis → Y)
    (T : X ≃ Y) : MeasurePreserving (pull h f T) (volume : Measure (Field Y SU2)) volume := by
  let G (l : X × Axis) : SU2 → SU2 := if h.reflected l.2 then Inv.inv else id
  have hg (l : X × Axis) : MeasurePreserving (G l) volume volume := by
    unfold G
    split
    · exact ⟨measurable_inv, Measure.inv_eq_self _⟩
    · exact MeasurePreserving.id _
  let a := Block.links h f T
  have he : MeasurePreserving (fun U : Field Y SU2 => fun l => U (a l)) volume volume :=
    (volume_measurePreserving_piCongrLeft (fun _ : Y × Axis => SU2) a).symm
  have hh : pull h f T (E := SU2) =
      (fun V : Field X SU2 => fun l => G l (V l)) ∘ (fun U => fun l => U (a l)) := by
    ext1 U
    funext l
    cases hc : h.reflected l.2 <;> simp [pull, CenteredWords.read, letter, a, Block.links, G, hc]
  rw [hh]
  exact (measurePreserving_pi (fun _ => volume) (fun _ => volume) hg).comp he

namespace Block

open WilsonKernelTransport

variable [Fintype X] [Fintype Y] (B : Block X Y)

def output (s : ℝ) (W : C(Field Y SU2, ℝ)) : C(Field X SU2, ℝ) :=
  generated volume volume (B.kernel s) W

theorem output_pos (s : ℝ) (W : C(Field Y SU2, ℝ)) (hW : ∀ U, 0 < W U) :
    ∀ V, 0 < B.output s W V :=
  generated_pos volume volume (B.kernel s) W hW

theorem partition (s : ℝ) (W : C(Field Y SU2, ℝ)) :
    (∫ V, B.output s W V) = ∫ U, W U :=
  partition_generated volume volume (B.kernel s) W

private theorem output_change {X' Y' : Type} [AddCommGroup X'] [AddCommGroup Y']
    [Fintype X'] [Fintype Y'] (B' : Block X' Y') (s : ℝ) (W : C(Field Y SU2, ℝ))
    (W' : C(Field Y' SU2, ℝ)) (S : Field Y' SU2 → Field Y SU2)
    (hs : MeasurePreserving S volume volume)
    (hw : ∀ U, W (S U) = W' U) (V : Field X SU2) (V' : Field X' SU2)
    (h : ∀ U, B.density s (V,S U) = B'.density s (V',U)) :
    B.output s W V = B'.output s W' V' := by
  have hc : Continuous (fun U => W U * B.density s (V,U)) :=
    W.continuous.mul ((B.density s).continuous.comp (continuous_const.prodMk continuous_id))
  have hi := integral_map_of_stronglyMeasurable (μ := (volume : Measure (Field Y' SU2))) hs.measurable hc.stronglyMeasurable
  rw [hs.map_eq] at hi
  simp_rw [h, hw] at hi
  exact hi

theorem output_pull {X' Y' : Type} [AddCommGroup X'] [AddCommGroup Y']
    [Fintype X'] [Fintype Y'] (B' : Block X' Y') (hk : B.k = B'.k) (s : ℝ)
    (h : Hypercubic4) (T : X ≃ X') (S : Y ≃ Y') (hs : Respects h B.fine B'.fine S)
    (ha : ∀ x, S (B.anchor x) = B'.anchor (T x))
    (W : C(Field Y SU2, ℝ)) (W' : C(Field Y' SU2, ℝ))
    (hw : ∀ U, W (pull h B'.fine S U) = W' U) (V : Field X' SU2) :
    B.output s W (pull h B'.coarse T V) = B'.output s W' V :=
  B.output_change B' s W W' _ (preserving_pull h B'.fine S) hw _ _
    (fun U => B.density_pull B' hk s h T S hs ha U V)

theorem output_gauge (s : ℝ) (W : C(Field Y SU2, ℝ))
    (g : Y → SU2) (hw : ∀ U, W (gauge B.fine g U) = W U) (V : Field X SU2) :
    B.output s W (gauge B.coarse (g ∘ B.anchor) V) = B.output s W V := by
  have hm : MeasurePreserving (gauge B.fine g) (volume : Measure (Field Y SU2)) volume :=
    measurePreserving_pi (fun _ => (volume : Measure SU2)) (fun _ => volume)
      (fun l => (measurePreserving_mul_right volume _).comp (measurePreserving_mul_left volume _))
  exact B.output_change B s W W _ hm hw _ _ (fun U => B.density_gauge s g U V)

omit [Fintype Y] in
theorem log_density (s : ℝ) (U : Field Y SU2) (V V' : Field X SU2) :
    |Real.log (B.density s (V,U)) - Real.log (B.density s (V',U))| ≤
      |s| * ∑ l, ‖quaternion (V l) - quaternion (V' l)‖ := by
  have hd (W : Field X SU2) :
      Real.log (B.density s (W,U)) =
        ∑ l, (s * pairing (W l) (B.center U l) - Real.log (Z s (B.center U l))) := by
    change Real.log (∏ l, rho s (B.center U l) (W l)) = _
    rw [Real.log_prod fun _ _ => (rho_pos ..).ne']
    refine sum_congr rfl fun l _ => ?_
    rw [rho, Real.log_div (weight_pos ..).ne' (Z_pos ..).ne']
    simp [weight]
  rw [hd, hd, ← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => ?_)
  rw [sub_sub_sub_cancel_right, ← mul_sub, abs_mul, pairing, pairing, ← inner_sub_left]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (norm_mean_le ..))

/-- The cost depends only on the last inverse width and the changed links.
The input need only be positive, with no bound away from zero in the estimate. -/
theorem log_output (s : ℝ) (W : C(Field Y SU2, ℝ)) (hw : ∀ U, 0 < W U)
    (V V' : Field X SU2) :
    |Real.log (B.output s W V) - Real.log (B.output s W V')| ≤
      |s| * ∑ l, ‖quaternion (V l) - quaternion (V' l)‖ := by
  let d := |s| * ∑ l, ‖quaternion (V l) - quaternion (V' l)‖
  have hi (A : Field X SU2) : Integrable (fun U => W U * B.density s (A,U)) volume :=
    CompactTransferGap.IntegralKernel.integrable_continuous_fun _
      (W.continuous.mul ((B.density s).continuous.comp (continuous_const.prodMk continuous_id)))
  have cmp (A C : Field X SU2)
      (h : ∀ U, Real.log (B.density s (A,U)) - Real.log (B.density s (C,U)) ≤ d) :
      Real.log (B.output s W A) - Real.log (B.output s W C) ≤ d := by
    have H : B.output s W A ≤ Real.exp d * B.output s W C := by
      change (∫ U, W U * B.density s (A,U)) ≤ Real.exp d * ∫ U, W U * B.density s (C,U)
      rw [← integral_const_mul]
      refine integral_mono (hi A) ((hi C).const_mul _) fun U => ?_
      have he := Real.exp_le_exp.mpr (sub_le_iff_le_add.mp (h U))
      rw [Real.exp_add, Real.exp_log (B.density_pos ..), Real.exp_log (B.density_pos ..)] at he
      rw [mul_left_comm (Real.exp d)]
      exact mul_le_mul_of_nonneg_left he (hw U).le
    have hh := Real.log_le_log (B.output_pos s W hw A) H
    rw [Real.log_mul (Real.exp_pos _).ne' (B.output_pos s W hw C).ne', Real.log_exp] at hh
    exact sub_le_iff_le_add.mpr hh
  have hh (U) := abs_le.mp (B.log_density s U V V')
  refine abs_le.mpr ⟨?_, cmp V V' fun U => (hh U).2⟩
  apply neg_le.mp
  rw [neg_sub]
  refine cmp V' V fun U => ?_
  unfold d
  linarith only [(hh U).1]

end Block

/-- The four periods are independent. In particular time need not have
the spatial period. -/
abbrev Box (n : Axis → ℕ) := ∀ i, ZMod (n i)

def unit (n : Axis → ℕ) (i : Axis) : Box n := fun j => if j = i then 1 else 0

abbrev dilate (k : ℕ) (n : Axis → ℕ) : Axis → ℕ := fun i => (2*k+1) * n i

def scale (b n : ℕ) : ZMod n →+ ZMod (b * n) :=
  ZMod.lift n ⟨AddMonoidHom.mk' (fun j : ℤ => (b : ZMod (b * n)) * j)
    (by intro i j; simp [mul_add]), by
      change (b : ZMod (b * n)) * ((n : ℤ) : ZMod (b * n)) = 0
      rw [Int.cast_natCast, ← Nat.cast_mul, ZMod.natCast_self]⟩

theorem scale_one (b n : ℕ) : scale b n 1 = b := by
  have h (j : ℤ) : scale b n j = (b : ZMod (b*n)) * (j : ZMod (b*n)) := by simp [scale]
  simpa using h 1

def anchor (k : ℕ) (n : Axis → ℕ) (x : Box n) : Box (dilate k n) :=
  fun i => scale (2*k+1) (n i) (x i)

def rectangle (k : ℕ) (n : Axis → ℕ) : Block (Box n) (Box (dilate k n)) where
  k := k
  coarse := unit n
  fine := unit (dilate k n)
  anchor := anchor k n
  step := by
    intro x i
    funext j
    by_cases hj : j = i
    · subst j
      change scale (2*k+1) (n i) (x i + unit n i i) =
        scale (2*k+1) (n i) (x i) + (2*k+1) • unit (dilate k n) i i
      rw [show unit n i i = 1 by simp [unit], show unit (dilate k n) i i = 1 by simp [unit]]
      simp only [map_add, scale_one, nsmul_eq_mul, mul_one]
    · change scale (2*k+1) (n j) (x j + unit n i j) =
        scale (2*k+1) (n j) (x j) + (2*k+1) • unit (dilate k n) i j
      rw [show unit n i j = 0 by simp [unit,hj],
        show unit (dilate k n) i j = 0 by simp [unit,hj], smul_zero, add_zero, add_zero]

theorem anchor_inj (k : ℕ) (n : Axis → ℕ) [∀ i, NeZero (n i)] :
    Function.Injective (anchor k n) := by
  intro x y he
  funext i
  have hv (z : ZMod (n i)) :
      (scale (2*k+1) (n i) z).val = (2*k+1) * z.val := by
    have hc : scale (2*k+1) (n i) z =
        (((2*k+1) * z.val : ℕ) : ZMod ((2*k+1) * n i)) := by
      have ha (j : ℤ) : scale (2*k+1) (n i) j = ((2*k+1 : ℕ) : ZMod ((2*k+1)*n i)) * j := by
        simp [scale]
      simpa using ha (z.val : ℤ)
    rw [hc, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_left z.val_lt (by omega))]
  have hh := congrArg (fun z : Box (dilate k n) => (z i).val) he
  change (scale (2*k+1) (n i) (x i)).val = (scale (2*k+1) (n i) (y i)).val at hh
  rw [hv, hv] at hh
  exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left (by omega) hh)

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock
