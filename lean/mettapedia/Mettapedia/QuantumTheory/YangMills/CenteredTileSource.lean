import Mettapedia.QuantumTheory.YangMills.CenteredTileHistory

/-!
# Exponential sources under normalized centered integration

Use the minimum of the energy plus the proved saving and subtract
the original minimum. This gives a continuous gain observable. The
kernel bound halves precision only on the tested links. The price in
the exponent counts those links and is independent of the mean.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Quaternion Classical BigOperators

namespace Mettapedia.QuantumTheory.YangMills.CenteredTileBound.Exchange

open CenteredConnectors CenteredWords SU2CenteredBlock
open SU2WilsonBlockPilot (SU2)
open Mettapedia.Combinatorics.PolymerGas.CoverBox (box)
open Mettapedia.Combinatorics.PolymerGas.CoverBox
open Mettapedia.Combinatorics.PolymerGas.CoverBox.Packing
open MeasureTheory
open SU2WilsonForwardNoise (History square_nonneg)
open CompactTransferGap.IntegralKernel (integrable_continuous_fun)
open SU2WilsonCoordinates (quaternion_one norm_quaternion_sub_one_sq)
open SU2WilsonBlockIntegration (potential)
open StrongCouplingCrossing (Plane)

variable {n : Axis → ℕ} {k l : ℕ}

theorem face_square (V : Field (Box n) SU2) (x : Box n) (i j : Axis) :
    (front V x i j)^2 = 2*potential (face (unit n) V x (i,false) (j,false)) := by
  simp only [front,curve,gap,quaternion_one,norm_quaternion_sub_one_sq]

theorem local_action (V : Field (Box n) SU2) (H : Finset (Box n)) :
    faces V H 2 = 4 * ∑ x ∈ H, ∑ p : Plane 4, potential
      (face (unit n) V x (p.1.1,false) (p.1.2,false)) := by
  rw [faces,reorder,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  let f (i j : Axis) := (front V x i j)^2
  have hh := ordered_planes f (fun i j => by unfold f; rw [front_swap V x i j])
    (fun i => by
      have he : face (unit n) V x (i,false) (i,false) = 1 := by unfold face; group
      simp [f,front,curve,he,gap])
  change (∑ i, ∑ j, f i j) = _
  rw [← hh]
  simp only [f,face_square,← mul_sum]
  ring

@[fun_prop] theorem continuous_front (x : Box n) (i j : Axis) :
    Continuous (fun V : Field (Box n) SU2 => front V x i j) := by
  simp only [front,curve,gap,face,CenteredWords.read,Bool.false_eq_true,↓reduceIte]
  fun_prop

variable [∀ i, NeZero (n i)]
variable (q p : Budget) (V : Field (Box n) SU2) (H : Finset (Box n))

theorem global_action : faces V univ 2 = 4 * action (unit n) V := by
  rw [local_action,sum_comm]
  rfl

omit [∀ i, NeZero (n i)] in
@[fun_prop] theorem continuous_expense (k : ℕ) (Z : Finset (Box n)) :
    Continuous (fun V : Field (Box n) SU2 =>
      q.expense (2*k+1) 7 H (density k V) Z) := by
  unfold Budget.expense density corrected
  fun_prop

def sourceCredit (k l : ℕ) (q : Budget) (V : Field (Box n) SU2) (H : Finset (Box n)) :=
  (univ.inf' univ_nonempty fun Z => q.expense (2*k+1) 7 H (density k V) Z +
    (faces V (outside 7 H Z) 3 + q.unit/2*(crowded l Z).card)) - budget k q V H

theorem credit_bounds (k l : ℕ) :
    0 ≤ sourceCredit k l q V H ∧ sourceCredit k l q V H ≤ saving k l q V H := by
  rw [sourceCredit]
  constructor
  · refine sub_nonneg.mpr (le_inf' _ _ fun Z _ => ?_)
    exact (q.reserve_le _ _ _ _ Z).trans (le_add_of_nonneg_right
      (add_nonneg (faces_nn _ _ _) (mul_nonneg (div_nonneg q.unit_nonneg (by norm_num))
        (Nat.cast_nonneg _))))
  · obtain ⟨Z,hz⟩ := q.optimal (2*k+1) 7 H (density k V)
    have hh := saving_ge (l := l) q V H (k := k) hz
    refine sub_le_iff_le_add.mpr (le_trans (inf'_le _ (mem_univ Z)) ?_)
    rw [add_comm (saving _ _ _ _ _)]
    exact add_le_add (le_of_eq hz.symm) hh

@[fun_prop] theorem continuous_budget (k : ℕ) :
    Continuous (fun V : Field (Box n) SU2 => budget k q V H) :=
  Continuous.finset_inf'_apply univ_nonempty fun Z _ => continuous_expense _ _ _ Z

@[fun_prop] theorem continuous_credit (k l : ℕ) :
    Continuous (fun V : Field (Box n) SU2 => sourceCredit k l q V H) := by
  unfold sourceCredit
  exact Continuous.sub (Continuous.finset_inf'_apply univ_nonempty fun Z _ =>
    (continuous_expense q H k Z).add (by unfold faces; fun_prop)) (continuous_budget _ _ _)


variable (U : Field (Box (dilate k n)) SU2) (P : Finset (Box (dilate k n))) {s t : ℝ}

def forward (k : ℕ) (n : Axis → ℕ) (U : Field (Box (dilate k n)) SU2)
    {s : ℝ} (hs : 0 ≤ s) : History (Box n × Axis) where
  rank _ := 0
  mean i := ContinuousMap.const _ ((rectangle k n).center U i)
  precision _ := ContinuousMap.const _ s
  nonneg _ _ := hs
  past _ _ _ _ := ⟨rfl,rfl⟩

def tollLinks (H : Finset (Box n)) := Excess.rim H ×ˢ (univ : Finset Axis)

def logPrice (H : Finset (Box n)) := (tollLinks H).card * (3/2 * Real.log 2)

theorem score_eq (hs : 0 ≤ s) :
    ((forward k n U hs).half (tollLinks H)).score V =
      s/4 * patchNoise k n U V H - logPrice H := by
  rw [History.half_score]
  unfold logPrice
  congr 1
  rw [History.cost, tollLinks, sum_product, patchNoise, sum_comm, mul_sum]
  simp only [forward,ContinuousMap.const_apply,mul_sum,noise,Real.sq_sqrt (square_nonneg _ _)]

omit [∀ i, NeZero (n i)] in
theorem noise_nn : 0 ≤ patchNoise k n U V H :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem pointwise (hk : 1 ≤ k)
    (hq : 4*q.base ≤ (radius k)^2) (hp : p.Follows q) (hl : 2*l ≤ (2*k+1)^q.h)
    (hin : ∀ x ∈ H, box (patchRadius k) (anchor k n x) ⊆ P)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : t * noisePrice k ≤ s/4) :
    Real.exp (t * budget k p V H) * (rectangle k n).density s (V,U) ≤
      Real.exp (logPrice H + t * (budget k q U P - sourceCredit k l q U P)) *
      ((forward k n U hs).half (tollLinks H)).reduced.density V := by
  let G := forward k n U hs
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((G.half (tollLinks H)).domination V)
    (Real.exp_pos _).le)
  rw [← mul_assoc,← Real.exp_add,show (G.half (tollLinks H)).score V = _
    from score_eq V H U hs]
  apply mul_le_mul_of_nonneg_right _ ((rectangle k n).density_pos s (V,U)).le
  apply Real.exp_le_exp.mpr
  have hh := budget_step q p V H U P hk hq hp hl hin
  have hc := (credit_bounds q U P k l).2
  linarith only [mul_le_mul_of_nonneg_left hh ht,mul_le_mul_of_nonneg_left hc ht,
    mul_le_mul_of_nonneg_right hst (noise_nn V H U)]

theorem conditional_source (hk : 1 ≤ k)
    (hq : 4*q.base ≤ (radius k)^2) (hp : p.Follows q) (hl : 2*l ≤ (2*k+1)^q.h)
    (hin : ∀ x ∈ H, box (patchRadius k) (anchor k n x) ⊆ P)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : t * noisePrice k ≤ s/4) :
    (∫ V, Real.exp (t * budget k p V H) * (rectangle k n).density s (V,U)) ≤
      Real.exp (logPrice H + t * (budget k q U P - sourceCredit k l q U P)) := by
  let G := ((forward k n U hs).half (tollLinks H)).reduced
  let a := Real.exp (logPrice H + t * (budget k q U P - sourceCredit k l q U P))
  have he : (∫ V, a * G.density V) = a := by
    rw [integral_const_mul,volume_pi]
    change a * (∫ V, G.density V ∂History.haar (Box n × Axis)) = a
    rw [G.normalized,mul_one]
  refine le_trans ?_ he.le
  refine integral_mono (integrable_continuous_fun _ ?_)
    (integrable_continuous_fun _ (continuous_const.mul G.density.continuous))
    (fun V => pointwise q p V H U P hk hq hp hl hin hs ht hst)
  exact ((continuous_const.mul (continuous_budget p H k)).rexp).mul
    (((rectangle k n).density s).continuous.comp (continuous_id.prodMk continuous_const))


open WilsonBlockElimination WilsonKernelTransport

def tilted (k l : ℕ) (q : Budget) (t : ℝ) (H : Finset (Box n))
    (W : C(Field (Box n) SU2, ℝ)) : C(Field (Box n) SU2, ℝ) :=
  ⟨fun V => W V * Real.exp (t * sourceCredit k l q V H), by fun_prop⟩

def moment (k : ℕ) (q : Budget) (t : ℝ) (H : Finset (Box n))
    (W : C(Field (Box n) SU2, ℝ)) :=
  ∫ V, W V * Real.exp (t * budget k q V H)

theorem moment_mono {W W' : C(Field (Box n) SU2, ℝ)} (h : ∀ x, W x ≤ W' x) :
    moment k q t H W ≤ moment k q t H W' :=
  integral_mono (integrable_continuous_fun _ (W.continuous.mul
    (continuous_const.mul (continuous_budget q H k)).rexp))
    (integrable_continuous_fun _ (W'.continuous.mul
      (continuous_const.mul (continuous_budget q H k)).rexp))
    (fun V => mul_le_mul_of_nonneg_right (h V) (Real.exp_pos _).le)

/-- The weighted density may itself have been produced by arbitrarily
many integrations. The inequality includes the positive input credit
as an exponential insertion before applying the actual kernel. -/
theorem integrated (hk : 1 ≤ k)
    (hq : 4*q.base ≤ (radius k)^2) (hp : p.Follows q) (hl : 2*l ≤ (2*k+1)^q.h)
    (hin : ∀ x ∈ H, box (patchRadius k) (anchor k n x) ⊆ P)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : t * noisePrice k ≤ s/4)
    {W : C(Field (Box (dilate k n)) SU2, ℝ)} (hw : ∀ U, 0 ≤ W U) :
    moment k p t H ((rectangle k n).output s (tilted k l q t P W)) ≤
      Real.exp (logPrice H) * moment k q t P W := by
  let F : C(Field (Box n) SU2, ℝ) :=
    ⟨fun V => Real.exp (t * budget k p V H), by fun_prop⟩
  let B := rectangle k n
  let J := WilsonKernelTransport.joint volume (B.kernel s) (tilted k l q t P W)
  let A := J * lift (I := Field (Box (dilate k n)) SU2) F
  change (∫ V, (marginal volume J * F) V) ≤ _
  rw [← marginal_mul_lift,integral_marginal,integral_prod_symm _
    (integrable_continuous_fun _ A.continuous),moment,← integral_const_mul]
  have hc : Continuous (fun U : Field (Box (dilate k n)) SU2 => Real.exp (logPrice H) *
      (W U * Real.exp (t * budget k q U P))) := by fun_prop
  refine integral_mono (integrable_continuous_fun _ ?_) (integrable_continuous_fun _ hc) ?_
  · exact (marginal volume (A.comp (⟨Prod.swap,continuous_swap⟩))).continuous
  intro U
  change (∫ V, W U * Real.exp (t * sourceCredit k l q U P) * B.density s (V,U) *
    Real.exp (t * budget k p V H)) ≤ _
  simp_rw [mul_assoc (W U * _),mul_comm (B.density s _)]
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (conditional_source q p H U P hk hq hp hl hin hs ht hst)
    (mul_nonneg (hw U) (Real.exp_pos _).le)).trans_eq ?_
  change W U * Real.exp _ * Real.exp _ = Real.exp _ * (W U * Real.exp _)
  rw [mul_assoc, ← Real.exp_add, mul_left_comm, ← Real.exp_add]
  congr 2
  ring

end Mettapedia.QuantumTheory.YangMills.CenteredTileBound.Exchange
