import Mettapedia.QuantumTheory.YangMills.RepairIteration

/-!
# Exponential moments of all the charged steps

A continuous test at the end of the chain is integrated against the
normalized Haar kernels and the field-dependent choices of repair.
At each test, mark the entire input cubic and the number of replacements.
The cost of the precision changes is at most geometric in the volumes.
-/

set_option autoImplicit false
noncomputable section

open Finset MeasureTheory
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.PuncturedGauge.Scheme

open CenteredConnectors CenteredWords SU2CenteredBlock CenteredTileBound
open CenteredTileBound.Exchange
open SU2WilsonBlockPilot (SU2)
open CompactTransferGap.IntegralKernel (integrable_continuous_fun)
open SU2WilsonForwardNoise (History)

variable {k : ℕ} (D : Scheme k) {n : Axis → ℕ} [∀ i, NeZero (n i)]
    {t s z : ℝ} (F : C(Field (Box n) SU2,ℝ))

/-- The credit may depend on the input links and the chosen repairs.
Only the noise on the indicated patch changes precision. -/
theorem conditional_tilt (W : Field (Box (dilate k n)) SU2)
    (H : Finset (Box n)) (hs : 0 ≤ s) {d a : ℝ}
    (h : ∀ V, Real.exp d * F V ≤ Real.exp (a + s/4 * patchNoise k n W V H)) :
    Real.exp d * (SU2CenteredBlock.rectangle k n).forward s F W ≤ Real.exp (a + logPrice H) := by
  let G := Exchange.forward k n W hs
  let J := (G.half (tollLinks H)).reduced
  let b := Real.exp (a + logPrice H)
  have he : (∫ V, b * J.density V) = b := by
    rw [integral_const_mul,volume_pi]
    change b * (∫ V, J.density V ∂History.haar (Box n × Axis)) = b
    rw [J.normalized,mul_one]
  refine le_trans ?_ he.le
  let B := SU2CenteredBlock.rectangle k n
  have hd : Continuous (fun V => B.density s (V,W)) :=
    (B.density s).continuous.comp (continuous_id.prodMk continuous_const)
  change Real.exp d * (∫ V, B.density s (V,W) * F V) ≤ _
  rw [← integral_const_mul]
  refine integral_mono (integrable_continuous_fun _ (continuous_const.mul (hd.mul F.continuous)))
    (integrable_continuous_fun _ (continuous_const.mul J.density.continuous)) ?_
  intro V
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((G.half (tollLinks H)).domination V)
    (Real.exp_pos (a + logPrice H)).le)
  dsimp only
  rw [mul_comm (B.density s _),← mul_assoc,← mul_assoc,← Real.exp_add,
    show (G.half (tollLinks H)).score V = _ from score_eq V H W hs,
    show a + logPrice H + (s/4 * patchNoise k n W V H - logPrice H) =
      a + s/4 * patchNoise k n W V H by ring]
  exact mul_le_mul_of_nonneg_right (h V) (B.density_pos _ _).le

theorem charged (ht : 0 ≤ t) (hs : t * noisePrice k ≤ s/4)
    (hF : ∀ V, F V ≤ Real.exp (z + t * budget k D.q V univ))
    (U W : Field (Box (dilate k n)) SU2) (c : ℝ)
    (h : ∀ V, budget k D.q V univ + D.coefficient * c ≤
      budget k D.q U univ + noisePrice k * patchNoise k n W V univ) :
    Real.exp (t * D.coefficient * c) * (SU2CenteredBlock.rectangle k n).forward s F W ≤
      Real.exp (z + logPrice (univ : Finset (Box n)) + t * budget k D.q U univ) := by
  rw [add_right_comm z]
  refine conditional_tilt (s := s) F W univ (by linarith only [hs,mul_nonneg ht (price_pos k).le]) ?_
  intro V
  refine le_trans (mul_le_mul_of_nonneg_left (hF V) (Real.exp_pos _).le) ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left (h V) ht, mul_le_mul_of_nonneg_right hs
    (noise_nn V univ W)]

def transfer (test : Bool) (choice : Test.Draw (dilate k n)) (s t : ℝ) :
    C(Field (Box (dilate k n)) SU2,ℝ) :=
  if test then
    ⟨fun U => ∑ A, D.T.prob U A * (Real.exp (t * D.coefficient * D.charge choice A U) *
      (SU2CenteredBlock.rectangle k n).forward s F (D.replaced choice A U)), by
      apply continuous_finsetSum
      intro A _
      refine (D.T.prob_continuous A).mul (Continuous.mul ?_
        (((SU2CenteredBlock.rectangle k n).forward s F).continuous.comp (LocalAxes.assemble_continuous D.m D.R _ _)))
      unfold charge faces
      fun_prop⟩
  else (SU2CenteredBlock.rectangle k n).forward s F

theorem transfer_bound (ht : 0 ≤ t) (hs : t * noisePrice k ≤ s/4)
    (test : Bool) (choice : Test.Draw (dilate k n)) (hn : ∀ i, 2*D.m < dilate k n i)
    (hF : ∀ V, F V ≤ Real.exp (z + t * budget k D.q V univ))
    (U : Field (Box (dilate k n)) SU2) :
    D.transfer F test choice s t U ≤
      Real.exp (z + logPrice (univ : Finset (Box n)) + t * budget k D.q U univ) := by
  cases test with
  | false =>
    have hh := D.charged F ht hs hF U U 0 fun V => by
      rw [mul_zero,add_zero]
      exact (le_add_of_nonneg_right (saving_nn D.q U univ k D.l)).trans
        (budget_step D.q D.q V univ U univ D.odd D.small
          (follows_self _) D.deep (fun _ _ => subset_univ _))
    rw [mul_zero, Real.exp_zero,one_mul] at hh
    exact hh
  | true =>
    let b := Real.exp (z + logPrice (univ : Finset (Box n)) + t * budget k D.q U univ)
    have he : ∑ A, D.T.prob U A * b = b := by rw [← sum_mul,D.T.total,one_mul]
    refine le_trans ?_ he.le
    simp only [transfer, ↓reduceIte,ContinuousMap.coe_mk]
    refine sum_le_sum fun A _ => ?_
    by_cases hp : D.T.prob U A = 0
    · simp [hp]
    exact mul_le_mul_of_nonneg_left (D.charged F ht hs hF U _ _
      (fun V => D.one hn choice A U V hp)) (D.T.prob_nonneg U A)

theorem transfer_unit (test : Bool) (choice : Test.Draw (dilate k n)) (s : ℝ) :
    D.transfer 1 test choice s 0 = 1 := by
  let B := SU2CenteredBlock.rectangle k n
  have he (W) : B.forward s 1 W = 1 := by
    change (∫ V, B.density s (V,W) * (1:ℝ)) = 1
    simp only [mul_one,B.normalized]
  ext U
  change _ = (1:ℝ)
  cases test
  · exact he U
  · simp only [transfer,↓reduceIte,ContinuousMap.coe_mk,zero_mul,Real.exp_zero,one_mul]
    simp only [← show B = SU2CenteredBlock.rectangle k n from rfl,he,mul_one,D.T.total]

def drawAverage {a : Axis → ℕ} [∀ i, NeZero (a i)]
    (G : Test.Draw a → C(Field (Box a) SU2,ℝ)) : C(Field (Box a) SU2,ℝ) :=
  ⟨fun U => (Fintype.card (Test.Draw a) : ℝ)⁻¹ * ∑ c, G c U,
    continuous_const.mul (continuous_finsetSum _ fun c _ => (G c).continuous)⟩

theorem drawAverage_const {a : Axis → ℕ} [∀ i, NeZero (a i)]
    (G : C(Field (Box a) SU2,ℝ)) : drawAverage (fun _ => G) = G := by
  ext U
  have hc : (Fintype.card (Test.Draw a) : ℝ) ≠ 0 := by positivity
  simp only [drawAverage,ContinuousMap.coe_mk,sum_const,card_univ,nsmul_eq_mul,← mul_assoc,
    inv_mul_cancel₀ hc,one_mul]

theorem drawAverage_le {a : Axis → ℕ} [∀ i, NeZero (a i)]
    {G : Test.Draw a → C(Field (Box a) SU2,ℝ)} {U : Field (Box a) SU2} {b : ℝ}
    (h : ∀ c, G c U ≤ b) : drawAverage G U ≤ b := by
  have hc : (Fintype.card (Test.Draw a) : ℝ) ≠ 0 := by positivity
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) (fun c _ => h c))
    (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) (Fintype.card (Test.Draw a))))).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc,inv_mul_cancel₀ hc,one_mul]

variable (test : ℕ → Bool)

/-- At each test average over the priorities and independent frames.
As for the Wilson evolution, the final precision is listed first. -/
def chain (t : ℝ) : (n : Axis → ℕ) → [∀ i, NeZero (n i)] → (r : List ℝ) →
    C(Field (Box n) SU2,ℝ) → C(Field (Box (periods n (schedule k r))) SU2,ℝ)
  | _, _, [], F => F
  | n, _, s::r, F => chain t (dilate k n) r
      (drawAverage fun c => D.transfer F (test r.length) c s t)

def toll (k : ℕ) : (n : Axis → ℕ) → [∀ i, NeZero (n i)] → List ℝ → ℝ
  | _, _, [] => 0
  | n, _, _::r => logPrice (univ : Finset (Box n)) + toll k (dilate k n) r

theorem chain_unit (r : List ℝ) : D.chain test 0 n r 1 = 1 := by
  induction r generalizing n with
  | nil => rfl
  | cons s r ih =>
    simp only [chain,D.transfer_unit,drawAverage_const]
    exact ih

theorem chain_bound (ht : 0 ≤ t) (r : List ℝ) (hs : ∀ s ∈ r, t * noisePrice k ≤ s/4)
    (hn : ∀ i, 2*D.m < dilate k n i)
    (hF : ∀ V, F V ≤ Real.exp (z + t * budget k D.q V univ))
    (U : Field (Box (periods n (schedule k r))) SU2) :
    D.chain test t n r F U ≤ Real.exp (z + toll k n r + t * budget k D.q U univ) := by
  induction r generalizing n z with
  | nil =>
    rw [chain,toll,add_zero]
    exact hF U
  | cons s r ih =>
    rw [chain,toll,← add_assoc]
    have hn' (i) := lt_of_lt_of_le (hn i) (Nat.le_mul_of_pos_left (dilate k n i)
      (Nat.succ_pos (2*k)))
    exact ih _ (fun u hu => hs u (List.mem_cons_of_mem _ hu)) hn'
      (fun W => drawAverage_le fun c => D.transfer_bound F ht (hs s List.mem_cons_self) _ c hn hF W) U

theorem logPrice_all (n : Axis → ℕ) [∀ i, NeZero (n i)] :
    logPrice (univ : Finset (Box n)) = 6 * Real.log 2 * Fintype.card (Box n) := by
  simp only [logPrice,tollLinks,Excess.rim,union_eq_left.mpr (subset_univ _),card_product,card_univ,
    show Fintype.card Axis = 4 from rfl,Nat.cast_mul]
  push_cast
  ring

theorem volume_dilate (k : ℕ) (n : Axis → ℕ) [∀ i, NeZero (n i)] :
    Fintype.card (Box (dilate k n)) = (2*k+1)^4 * Fintype.card (Box n) := by
  simp only [Box,Fintype.card_pi,ZMod.card,dilate,prod_mul_distrib,prod_const,
    card_univ,show Fintype.card Axis = 4 from rfl]

/-- Exact, including the loss of the final volume. -/
theorem toll_exact (k : ℕ) (r : List ℝ) :
    ((2*(k:ℝ)+1)^4 - 1) * toll k n r = 6 * Real.log 2 *
      ((Fintype.card (Box (periods n (schedule k r))):ℝ) - Fintype.card (Box n)) := by
  induction r generalizing n with
  | nil =>
    change _ * (0:ℝ) = _ * ((Fintype.card (Box n):ℝ) - Fintype.card (Box n))
    ring
  | cons s r ih =>
    rw [toll,logPrice_all,mul_add,ih,volume_dilate]
    change _ = _ * ((Fintype.card (Box (periods (dilate k n) (schedule k r))):ℝ) - _)
    push_cast
    ring

open WilsonBlockElimination (expectation partition_pos)

/-- The reference measure remains the original Wilson measure. The factor
four converts ordered squared chords to the unordered Wilson action. -/
theorem wilson_bound (β : ℝ) (ht : 0 ≤ t) (r : List ℝ) (hs : ∀ s ∈ r, t * noisePrice k ≤ s/4)
    (hn : ∀ i, 2*D.m < dilate k n i)
    (hF : ∀ V, F V ≤ Real.exp (z + t * budget k D.q V univ)) :
    let a := periods n (schedule k r)
    expectation volume (wilson (unit a) β) (D.chain test t n r F) ≤
      Real.exp (z + toll k n r) * (∫ U, wilson (unit a) (β-4*t) U) /
        (∫ U, wilson (unit a) β U) := by
  intro a
  let W := wilson (unit a) β
  let G := wilson (unit a) (β-4*t)
  let J := D.chain test t n r F
  have hw : ∀ U, 0 < W U := fun _ => Real.exp_pos _
  refine div_le_div_of_nonneg_right ?_ (partition_pos volume W hw).le
  rw [← integral_const_mul]
  refine integral_mono (integrable_continuous_fun _ (W.continuous.mul J.continuous))
    (integrable_continuous_fun _ (continuous_const.mul G.continuous)) ?_
  intro U
  refine le_trans (mul_le_mul_of_nonneg_left (D.chain_bound F test ht r hs hn hF U)
    (hw U).le) ?_
  change Real.exp (-β * action (unit a) U) * _ ≤ _ *
    Real.exp (-(β-4*t) * action (unit a) U)
  rw [← Real.exp_add,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hh := budget_upper D.q U univ k
  rw [global_action] at hh
  linarith only [mul_le_mul_of_nonneg_left hh ht]

end Mettapedia.QuantumTheory.YangMills.PuncturedGauge.Scheme
