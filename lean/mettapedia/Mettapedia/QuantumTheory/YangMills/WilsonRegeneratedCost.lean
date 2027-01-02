import Mettapedia.QuantumTheory.YangMills.WilsonAntipodalEnergy
import Mettapedia.QuantumTheory.YangMills.WilsonRepeatedExtraction

/-!
# Comparing a regenerated marginal with the cost on a shared history

Both bounds below use the tilted density itself. The trial estimate
charges a logarithmic evaluation cost for each field. Its sensitivity
uses the actual four right derivatives in the earlier Taylor subtraction.
No estimate on the positive part of an independent second score enters.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open MeasureTheory Finset Real
open scoped Classical Quaternion

namespace Mettapedia.QuantumTheory.YangMills.WilsonRepeatedExtraction

open StrongCouplingCrossing (Link Site Plaquette)
open WilsonDyadicGeometry SU2WilsonBlockPilot SU2WilsonAveragedBlock
open SU2WilsonAveragedClassical SU2WilsonAveragedKernel SU2WilsonAveragedPaths
open SU2WilsonAveragedFiniteEnergy
open SU2WilsonAssembly.ScaleTwo (plaquetteAction)
open WilsonCollectiveResponse WilsonCollectiveResponse.LocalRetention
open WilsonCollectiveResponse.ScoreProfile (History)
open WilsonHolonomyMarginal WilsonAntipodalEnergy
open CompactTransferGap.IntegralKernel (integrable_continuous_fun)

section Variation

variable {n : ℕ}

/-- This bound counts only the mismatches whose indices occur in J. -/
theorem lift_variation (J : Finset (Item n)) (V W : Field n) :
    |liftPrice J V - liftPrice J W| ≤ 4*fieldChordDistance V W := by
  have hh (X Y : Field n) : liftPrice J X - liftPrice J Y ≤ 4*fieldChordDistance X Y := by
    rw [sub_le_comm]
    apply le_liftPrice
    intro U
    rw [sub_le_comm]
    refine le_trans (sub_le_sub_right (liftPrice_le J X U) _) ?_
    let c : Item n → ℝ := Sum.elim (fun _ => 0) (fun l => 4*fieldChord X Y l)
    have hc (i : Item n) : 0 ≤ c i := by
      cases i with
      | inl => exact le_rfl
      | inr l => exact mul_nonneg (by norm_num) (fieldChord_nonneg X Y l)
    rw [← sum_sub_distrib]
    refine le_trans (b:=∑ i ∈ J, c i) ?_ ?_
    · apply sum_le_sum
      rintro (p|l) _
      · simp [c,energy]
      have h := pairing_difference_le (X l) (Y l) (mean U l) (mean U l) (norm_mean_le U l)
      simp only [sub_self,norm_zero,zero_add] at h
      simp only [energy,c,Sum.elim_inr,fieldChord]
      linarith only [(abs_le.mp h).1]
    · refine (sum_le_sum_of_subset_of_nonneg (subset_univ J) (fun i _ _ => hc i)).trans_eq ?_
      simp [Fintype.sum_sum_type,c,fieldChordDistance,← mul_sum]
  exact abs_sub_le_iff.mpr ⟨hh V W,by rw [chord_symm]; exact hh W V⟩

def jetCost (β : ℝ) (g : C(ℝ,ℝ)) (k : ℕ) :=
  |iteratedDerivWithin k g (Set.Ici 0) 0| * (k.factorial : ℝ)⁻¹ *
    k * (2*β)^(k-1)

private lemma jet_move (β : ℝ) (g : C(ℝ,ℝ)) (k : ℕ)
    {x y : ℝ} (hx : |x| ≤ 2*β) (hy : |y| ≤ 2*β) :
    |(((k.factorial:ℝ)⁻¹ * (x-0)^k) • iteratedDerivWithin k g (Set.Ici 0) 0) -
      (((k.factorial:ℝ)⁻¹ * (y-0)^k) • iteratedDerivWithin k g (Set.Ici 0) 0)| ≤
        jetCost β g k * |x-y| := by
  simp only [sub_zero,smul_eq_mul,← sub_mul,← mul_sub,abs_mul,abs_inv,Nat.abs_cast]
  have h : |x^k - y^k| ≤ |x-y| * k * (2*β)^(k-1) := by
    refine (abs_pow_sub_pow_le (a:=x) (b:=y) (n:=k)).trans ?_
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _)) (max_le hx hy) _) (by positivity)
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (k.factorial:ℝ)⁻¹)) (abs_nonneg _)).trans_eq ?_
  unfold jetCost
  ring

theorem fourth_variation (β : ℝ) (g : C(ℝ,ℝ))
    {x y : ℝ} (hx : |x| ≤ 2*β) (hy : |y| ≤ 2*β) :
    |fourthTaylor g x - fourthTaylor g y| ≤
      (∑ k ∈ range 4, jetCost β g (k+1)) * |x-y| := by
  have h (m : ℕ) :
      |taylorWithinEval g m (Set.Ici 0) 0 x - taylorWithinEval g m (Set.Ici 0) 0 y| ≤
      (∑ k ∈ range m, jetCost β g (k+1)) * |x-y| := by
    induction m with
    | zero => simp [taylor_within_zero_eval]
    | succ m ih =>
      rw [taylorWithinEval_succ,taylorWithinEval_succ,sum_range_succ,add_mul _ _ |x-y|,add_sub_add_comm]
      refine (abs_add_le ..).trans (add_le_add ih ?_)
      simpa only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one] using
        jet_move β g (m+1) hx hy
  exact h 4

def faceCost (β : ℝ) (p : Plaquette 4 n) :=
  (4 + ∑ k ∈ range 4, jetCost β (radial β p) (k+1)) * β

theorem face_variation {β : ℝ} (hβ : 0 < β) (p : Plaquette 4 n) (V W : Field n) :
    let F := score _ (coupled_pos β) β p
    |F (β*plaquetteAction p V) - F (β*plaquetteAction p W)| ≤
      faceCost β p * fieldChordDistance V W := by
  let x := fun U => β*plaquetteAction p U
  have hx (U) : |x U| ≤ 2*β := by
    have hu := SU2WilsonBlockIntegration.potential_bounds (loop p U)
    rw [show x U = β*SU2WilsonBlockIntegration.potential (loop p U) by simp only [x,SU2WilsonAssembly.ScaleTwo.plaquetteAction_apply,loop],
      abs_mul,abs_of_pos hβ,abs_of_nonneg hu.1,mul_comm]
    exact mul_le_mul_of_nonneg_right hu.2 hβ.le
  have hy : |x V - x W| ≤ β*fieldChordDistance V W := by
    unfold x
    rw [← mul_sub,abs_mul,abs_of_pos hβ,SU2WilsonAssembly.ScaleTwo.plaquetteAction_apply,
      SU2WilsonAssembly.ScaleTwo.plaquetteAction_apply]
    exact mul_le_mul_of_nonneg_left ((potential_difference_le (loop p V) (loop p W)).trans
      (loop_chord p V W)) hβ.le
  have hg (U U' : Field n) : radial β p (x U) - radial β p (x U') ≤
      4*β*fieldChordDistance U U' := by
    rw [radial_loop hβ.ne',radial_loop hβ.ne',action,action,sub_sub_sub_cancel_left]
    exact (log_mass_le hβ.le _ _ _).trans (mul_le_mul_of_nonneg_left
      (by rw [norm_sub_rev]; exact loop_chord p U U') (by positivity))
  have hr := abs_sub_le_iff.mpr ⟨hg V W,by rw [chord_symm]; exact hg W V⟩
  have hp (k : ℕ) : 0 ≤ jetCost β (radial β p) k := by unfold jetCost; positivity
  have ht := (fourth_variation β (radial β p) (hx V) (hx W)).trans
    (mul_le_mul_of_nonneg_left hy (sum_nonneg (fun _ _ => hp _)))
  change |(radial β p (x V) - fourthTaylor (radial β p) (x V)) -
    (radial β p (x W) - fourthTaylor (radial β p) (x W))| ≤ _
  rw [sub_sub_sub_comm]
  exact (abs_sub ..).trans ((add_le_add hr ht).trans_eq (by unfold faceCost; ring))

end Variation

namespace First
variable {n : ℕ} (f : First n)

def markedCost (A : Faces (doubleIndex n)) := ∑ p ∈ A, faceCost f.β p

theorem marked_variation (hβ : 0 < f.β) (A : Faces (doubleIndex n))
    (V W : Field (doubleIndex n)) :
    |value f.β f.incoming A V - value f.β f.incoming A W| ≤
      f.markedCost A * fieldChordDistance V W := by
  simp only [value,ContinuousMap.coe_mk,← sum_sub_distrib,markedCost,sum_mul]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum (fun p _ => face_variation hβ p V W))

def boxCost (x : Site 4 (doubleIndex n)) :=
  21/20 * (f.markedCost (f.marked ∩ (f.box x).faces) + 199997/200000*f.β*4)

theorem correction_variation (hβ : 0 < f.β) (x : Site 4 (doubleIndex n))
    (V W : Field (doubleIndex n)) :
    |correction (f.box x) f.β f.incoming f.marked V -
      correction (f.box x) f.β f.incoming f.marked W| ≤ f.boxCost x * fieldChordDistance V W := by
  have hcorr (U : Field (doubleIndex n)) :
      correction (f.box x) f.β f.incoming f.marked U =
        21/20 * max (value f.β f.incoming (f.marked ∩ (f.box x).faces) U -
          199997/200000*f.β*liftPrice (f.box x).items U) 0 := rfl
  simp only [hcorr,boxCost,← mul_sub,abs_mul,
    abs_of_pos (show (0:ℝ) < 21/20 by norm_num)]
  rw [mul_assoc (21/20:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (abs_max_sub_max_le_abs ..).trans ?_
  rw [sub_sub_sub_comm,add_mul,mul_assoc _ 4]
  refine (abs_sub ..).trans (add_le_add (f.marked_variation hβ _ _ _) ?_)
  rw [← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < 199997/200000*f.β)]
  exact mul_le_mul_of_nonneg_left (lift_variation ..) (by positivity)

def sensitivity := f.markedCost f.marked + ∑ x, f.share*f.boxCost x

theorem debit_variation (hβ : 0 < f.β) (V W : Field (doubleIndex n)) :
    |f.debit V - f.debit W| ≤ f.sensitivity * fieldChordDistance V W := by
  rw [debit,ContinuousMap.sub_apply,ContinuousMap.sub_apply,sub_sub_sub_comm,
    sensitivity,add_mul]
  refine (abs_sub ..).trans (add_le_add (f.marked_variation hβ _ _ _) ?_)
  simp only [retained,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,
    ← sum_sub_distrib,sum_mul]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
  intro x _
  have hn : 0 ≤ f.share := by unfold share; positivity
  rw [← mul_sub,abs_mul,abs_of_nonneg hn,mul_assoc]
  exact mul_le_mul_of_nonneg_left (f.correction_variation hβ x V W) hn

/-- Cost in logarithmic units, referenced to the same two kernel
peaks for every pin. They cancel in the marginal ratio. -/
def facePrice (z : ℝ) (p : Plaquette 4 n) (g : SU2) :=
  peaks (doubleIndex n) f.β + peaks n f.β - log (marginal (f.generated z) p g)

def adjustedCost (z : ℝ) (W : Field n) (ω : History n) :=
  f.β * total W ω - z * f.debit ω.2

def middleCost (z : ℝ) := 69*f.β + |z| * f.sensitivity

def trialError (z : ℝ) :=
  finePrice (doubleIndex n) f.β +
  (Fintype.card (Link 4 n):ℝ)*kernelCorrection (4*f.β) +
  WilsonHolonomyMarginal.price (doubleIndex n) (f.middleCost z) + WilsonHolonomyMarginal.price n (8*f.β)

private lemma compare_kernel (hβ : 0 < f.β) (W : Field n) (V : Field (doubleIndex n)) :
    f.β*(4*softPenalty W V) ≤ peaks n f.β - log (density n (4*f.β) (W,V)) ∧
    peaks n f.β - log (density n (4*f.β) (W,V)) ≤
      f.β*(4*softPenalty W V) + (Fintype.card (Link 4 n):ℝ)*kernelCorrection (4*f.β) := by
  have hh := jointCost_ge_classicalAction hβ.le (by norm_num : (0:ℝ) ≤ 4) W V
  have hu := jointCost_le_classicalAction_add hβ.le (by norm_num : (0:ℝ) ≤ 4) W V
  rw [jointCost,sum_relativeKernelCost_eq_log_density,classicalAction] at hh hu
  unfold peaks
  constructor <;> linarith only [hh,hu]

private lemma middle_move (hβ : 0 < f.β) (z : ℝ) (W : Field n)
    (V V' : Field (doubleIndex n)) :
    log (f.prior z V * density n (4*f.β) (W,V)) -
      log (f.prior z V' * density n (4*f.β) (W,V')) ≤
        f.middleCost z * fieldChordDistance V' V := by
  have hv := log_density_difference_le (show 0 ≤ 4*f.β by positivity) W W V V'
  rw [fieldChordDistance_self,mul_zero,add_zero] at hv
  have hz := mul_le_mul_of_nonneg_left (f.debit_variation hβ V V') (abs_nonneg z)
  rw [← abs_mul] at hz
  have ho : log (f.original V) - log (f.original V') ≤
      4*f.β*fieldChordDistance V V' := log_coupled_le hβ.le _ _
  rw [log_mul (f.prior_pos z _).ne' (density_pos _ _ _).ne',
    log_mul (f.prior_pos z _).ne' (density_pos _ _ _).ne',prior_apply,prior_apply,
    log_mul (f.original_pos _).ne' (exp_pos _).ne',log_mul (f.original_pos _).ne'
      (exp_pos _).ne',log_exp,log_exp,chord_symm V' V,middleCost]
  linarith only [ho,(abs_le.mp hv).2,(abs_le.mp hz).2]

theorem generated_move (hβ : 0 < f.β) (z : ℝ) (W W' : Field n) :
    log (f.generated z W) - log (f.generated z W') ≤
      4*f.β*fieldChordDistance W W' := by
  let G (X : Field n) (V : Field (doubleIndex n)) :=
    f.prior z V * density n (4*f.β) (X,V)
  have hc X : Continuous (G X) := by unfold G; fun_prop
  have hp X V : 0 < G X V := mul_pos (f.prior_pos z V) (density_pos _ _ _)
  refine log_integral_le (hc W) (hc W') (hp W) (hp W') ?_
  intro V
  have hh := log_density_difference_le (show 0 ≤ 4*f.β by positivity) W W' V V
  rw [fieldChordDistance_self,mul_zero,zero_add] at hh
  simp only [G,log_mul (f.prior_pos z _).ne' (density_pos _ _ _).ne',add_sub_add_left_eq_sub]
  exact (abs_le.mp hh).2

/-- Trial path through all three fields. Both intermediate
integrations are under the actual tilted weight. -/
theorem facePrice_upper (hβ : 0 < f.β) (z : ℝ) (p : Plaquette 4 n)
    (W : Field n) (ω : History n) :
    f.facePrice z p (loop p W) ≤ f.adjustedCost z W ω + f.trialError z := by
  let G (V : Field (doubleIndex n)) := f.prior z V * density n (4*f.β) (W,V)
  have hc : Continuous G := by unfold G; fun_prop
  have hp V : 0 < G V := mul_pos (f.prior_pos z V) (density_pos _ _ _)
  have he := evaluation ω.2 (f.middleCost z) hc hp (f.middle_move hβ z W ω.2)
  change log (f.prior z ω.2 * density n (4*f.β) (W,ω.2)) - log (f.generated z W) ≤ _ at he
  rw [log_mul (f.prior_pos z _).ne' (density_pos _ _ _).ne',prior_apply,
    log_mul (f.original_pos _).ne' (exp_pos _).ne',log_exp] at he
  have ht := evaluation W (8*f.β) ((f.generated z).continuous.comp
    (continuous_pin_fixed p (loop p W))) (fun X => f.generated_pos z _) (by
      intro X
      refine (f.generated_move hβ z _ _).trans ?_
      have hl := pin_chord p (loop p W) (loop p W) W X
      rw [sub_self,norm_zero,zero_add,chord_symm W X] at hl
      linarith only [mul_le_mul_of_nonneg_left hl hβ.le])
  change log (f.generated z (pin p (loop p W) W)) -
    log (marginal (f.generated z) p (loop p W)) ≤ _ at ht
  rw [pin_self] at ht
  have hu := generatedCost_upper hβ.le ω.2 ω.1
  change peaks (doubleIndex n) f.β - log (f.original ω.2) ≤ _ at hu
  unfold facePrice adjustedCost total trialError
  linarith only [he,ht,hu,(f.compare_kernel hβ W ω.2).2]

private lemma log_bound {m : ℕ} (a : ℝ) {G : Field m → ℝ} (hc : Continuous G)
    (hp : ∀ x, 0 < G x) (h : ∀ x, log (G x) ≤ a) : log (∫ x, G x) ≤ a := by
  have hh := log_integral_le hc (continuous_const (y:=(1:ℝ))) hp (fun _ => one_pos)
    (c:=a) (by simpa using h)
  simpa using hh

/-- A common lower bound on the constrained price survives all
integrations, with no error on this side of the comparison. -/
theorem facePrice_lower (hβ : 0 < f.β) (z : ℝ) (p : Plaquette 4 n)
    (g : SU2) {a : ℝ} (h : ∀ W ω, loop p W = g → a ≤ f.adjustedCost z W ω) :
    a ≤ f.facePrice z p g := by
  rw [facePrice,le_sub_comm]
  apply log_bound _ ((f.generated z).continuous.comp (continuous_pin_fixed p g))
    (fun _ => f.generated_pos z _)
  intro Y
  let W := pin p g Y
  let G (V : Field (doubleIndex n)) := f.prior z V * density n (4*f.β) (W,V)
  refine log_bound _ (by unfold G; fun_prop : Continuous G)
    (fun V => mul_pos (f.prior_pos z V) (density_pos _ _ _)) ?_
  intro V
  have hh := generatedCost_lower hβ.le V
    (L:=a + z*f.debit V - f.β*(4*softPenalty W V)) (fun U => by
      have hh := h W (U,V) (loop_pin ..)
      simp only [adjustedCost,total] at hh
      linarith only [hh])
  change a + z*f.debit V - f.β*(4*softPenalty W V) ≤
    peaks (doubleIndex n) f.β - log (f.original V) at hh
  change log (f.prior z V * density n (4*f.β) (W,V)) ≤ _
  rw [log_mul (f.prior_pos z _).ne' (density_pos _ _ _).ne',
    prior_apply,log_mul (f.original_pos _).ne' (exp_pos _).ne',log_exp]
  linarith only [hh,(f.compare_kernel hβ W V).1]

theorem adjusted_nonneg (hf : f.Valid) {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1)
    (W : Field n) (ω : History n) : 0 ≤ f.adjustedCost z W ω := by
  have hh := sum_nonneg (s:=univ) (fun i _ => f.balance_nonneg hf hz W ω i)
  rw [balance_sum _ hf] at hh
  have he : 0 ≤ total W ω := add_nonneg
    ((SU2WilsonAssembly.ScaleTwo.totalAction_nonneg _ _).trans
      (action_le_classicalAction (by norm_num) _ _))
    (mul_nonneg (by norm_num) (softPenalty_nonneg ..))
  unfold spend at hh
  unfold adjustedCost
  linarith only [hh,mul_nonneg hf.1 he]

def pinAction (z : ℝ) (p : Plaquette 4 n) (g : SU2) :=
  log (marginal (f.generated z) p 1) - log (marginal (f.generated z) p g)

theorem pinAction_eq (z : ℝ) (p : Plaquette 4 n) (g : SU2) :
    f.pinAction z p g = f.facePrice z p g - f.facePrice z p 1 := by
  unfold pinAction facePrice
  ring

theorem pinAction_le (hf : f.Valid) (hβ : 0 < f.β)
    {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) (p : Plaquette 4 n)
    (W : Field n) (ω : History n) :
    f.pinAction z p (loop p W) ≤ f.adjustedCost z W ω + f.trialError z := by
  rw [pinAction_eq]
  exact (sub_le_self _ (f.facePrice_lower hβ z p 1 fun X y _ =>
    f.adjusted_nonneg hf hz X y)).trans (f.facePrice_upper hβ z p W ω)

theorem pinAction_physical_ge (hβ : 0 < f.β) (p : Plaquette 4 n)
    (g : SU2) {a : ℝ} (h : ∀ W ω, loop p W = g → a ≤ total W ω) :
    f.β*a - f.trialError 0 ≤ f.pinAction 0 p g := by
  rw [pinAction_eq]
  have hu := f.facePrice_upper hβ 0 p 1 (1,1)
  simp only [adjustedCost,total,classicalAction,SU2WilsonAveragedLimit.softPenalty_one,
    SU2WilsonAveragedLimit.action_one,mul_zero,zero_mul,add_zero,sub_zero,zero_add] at hu
  rw [show loop p 1 = 1 by simp [loop,StrongCouplingCrossing.holonomy]] at hu
  refine sub_le_sub (f.facePrice_lower hβ 0 p g ?_) hu
  intro W ω he
  simpa only [adjustedCost,zero_mul,sub_zero] using mul_le_mul_of_nonneg_left (h W ω he) hβ.le

/-- A price at the second step can be bounded below using a
single-step constrained minimum. This accounts for the complete
first field, even when some of its path averages vanish. -/
theorem lift_minimum (p : Plaquette 4 n) (W : Field n) (ω : History n) :
    minimum p (loop p W) ≤ 24 * total W ω := by
  refine (minimum_le p _ W ω.2 rfl).trans ?_
  unfold total
  rw [classicalAction]
  linarith only [PairCharge.total_le ω.2 ω.1,softPenalty_nonneg W ω.2]

/-- A zero-cost second turn after the first debit changes the price
of a specified holonomy. Both evaluation errors are retained. -/
theorem regeneration_shift (hf : f.Valid) (hβ : 0 < f.β) (p : Plaquette 4 n)
    (W : Field n) (ω : History n)
    (hu : f.adjustedCost 1 W ω ≤ f.β * (4/10000))
    (hl : 377/100 ≤ minimum p (loop p W)) :
    f.pinAction 1 p (loop p W) - f.pinAction 0 p (loop p W) <
      -(156/1000)*f.β + f.trialError 1 + f.trialError 0 := by
  have hi := f.pinAction_le hf hβ (z:=1) (by simp) p W ω
  have hj := f.pinAction_physical_ge hβ p (loop p W) (a:=377/2400) fun X y h => by
    have hh := lift_minimum p X y
    rw [h] at hh
    linarith only [hl,hh]
  linarith only [hi,hj,hu,hβ]

section Restoration

/-- Part of the log density kept at the two different steps. -/
def both (w : Window n) (B : Faces n) (z : ℝ)
    (W : Field n) (V : Field (doubleIndex n)) :=
  retained f.β f.incoming univ f.box (fun _ => f.share) f.marked V +
    ∑ x, f.hold w B z x W

theorem hold_sum_le (w : Window n) (B : Faces n) (hf : f.Valid)
    {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) (W : Field n) :
    ∑ x, f.hold w B z x W ≤
      ∑ p ∈ B, max (f.regenerated z p (f.β*plaquetteAction p W)) 0 := by
  rw [← w.weighted_faces B (fun p => max (f.regenerated z p (f.β*plaquetteAction p W)) 0)]
  refine sum_le_sum fun x _ => max_le ?_ ?_
  · refine (sub_le_self _ (f.budget_nonneg w hf hz x W)).trans ?_
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => le_max_left _ _) w.portion_pos.le
  exact mul_nonneg w.portion_pos.le (sum_nonneg fun _ _ => le_max_right _ _)

theorem earlier_energy (A : Faces (doubleIndex n)) (W : Field n) (ω : History n) :
    ∑ p ∈ A, plaquetteAction p ω.2 ≤ 24 * total W ω := by
  unfold total
  linarith only [PairCharge.marked_le A ω.2 ω.1,softPenalty_nonneg W ω.2]

theorem later_energy (B : Faces n) (W : Field n) (ω : History n) :
    ∑ p ∈ B, plaquetteAction p W ≤ 576 * total W ω := by
  have h := PairCharge.marked_le B W ω.2
  rw [classicalAction] at h
  unfold total
  linarith only [h,PairCharge.total_le ω.2 ω.1,softPenalty_nonneg W ω.2]

theorem marked_energy (B : Faces n) (W : Field n) (ω : History n) :
    (∑ p ∈ f.marked, plaquetteAction p ω.2) + (∑ p ∈ B, plaquetteAction p W) ≤
      600 * total W ω := by
  linarith only [earlier_energy f.marked W ω,later_energy B W ω]

/-- At one marked configuration the sign of the retained Taylor
polynomial suffices. No lower bound on the marginal is needed. -/
def TaylorNonneg {k : ℕ} (β : ℝ) (D : C(Field k,ℝ)) (hD : ∀ X, 0 < D X)
    (A : Faces k) (X : Field k) : Prop :=
  ∀ p ∈ A, 0 ≤ fourthTaylor (logProfile D hD β p) (β*plaquetteAction p X)

theorem score_bound {k : ℕ} {β : ℝ} (hβ : 0 < β)
    (D : C(Field (doubleIndex k),ℝ)) (hD : ∀ X, 0 < D X)
    (hG : ∀ (g : Site 4 (doubleIndex k) → SU2) X, D (gaugeAct g X) = D X)
    (A : Faces k) (X : Field k)
    (hP : TaylorNonneg β (coarseDensity k (4*β) D)
      (coarseDensity_pos _ _ _ hD) A X) :
    ∑ p ∈ A, max (score _ (coarseDensity_pos k (4*β) D hD) β p
      (β*plaquetteAction p X)) 0 ≤ 4*β*(∑ p ∈ A, plaquetteAction p X) := by
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  have he : plaquetteAction p X = SU2WilsonBlockIntegration.potential (loop p X) :=
    SU2WilsonAssembly.ScaleTwo.plaquetteAction_apply p X
  refine max_le ?_ ?_
  · rw [score,ContinuousMap.sub_apply]
    refine (sub_le_self _ (hP p hp)).trans ?_
    rw [logProfile_loop _ _ (SU2WilsonAveragedGauge.coarseDensity_gauge _ _ _ hG) hβ.ne',he]
    exact pin_upper p (by positivity : 0 ≤ 4*β) D hD hG _
  rw [he]
  exact mul_nonneg (by positivity) (SU2WilsonBlockIntegration.potential_bounds _).1

/-- Both retentions can be partially restored on a common history.
The assumptions on the Taylor polynomials test only the marked faces. -/
theorem restoration (w : Window n) (B : Faces n) (hf : f.Valid) (hβ : 0 < f.β)
    {z t : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (W : Field n) (ω : History n)
    (he : TaylorNonneg f.β f.original f.original_pos f.marked ω.2)
    (hl : TaylorNonneg f.β (f.generated z) (f.generated_pos z) B W) :
    z*f.debit ω.2 + t*f.secondDebit w B z W + 2/10^11*f.both w B z W ω.2 ≤
       (1-5/10^8)*f.β*total W ω := by
  have hh := f.joint_reserve w B hf hz ht W ω
  have ha := score_bound hβ (wilsonDensity (doubleIndex n) f.β)
    (wilsonDensity_pos _ _) (SU2WilsonAssembly.ScaleTwo.fineDensity_gauge _ _) _ _ he
  have hb := score_bound hβ (f.prior z) (f.prior_pos z) (f.prior_gauge z) _ _ hl
  have hc := (retained_le f.β f.incoming univ f.box (fun _ => f.share)
    hf.1 hf.2 f.marked ω.2).trans (mul_le_mul_of_nonneg_left ha (by norm_num))
  have hd := (f.hold_sum_le w B hf hz W).trans hb
  have hs := later_energy B W ω
  have hv := earlier_energy f.marked W ω
  have ht0 : 0 ≤ total W ω := add_nonneg
    ((SU2WilsonAssembly.ScaleTwo.totalAction_nonneg _ _).trans
      (action_le_classicalAction (by norm_num) _ _))
    (mul_nonneg (by norm_num) (softPenalty_nonneg ..))
  unfold both
  linarith only [hh,hc,hd,mul_le_mul_of_nonneg_left hs hf.1,
    mul_le_mul_of_nonneg_left hv hf.1,mul_nonneg hf.1 ht0]

/-- Joint absolute activity and a continuation of any length. The
support cost and the Taylor signs are needed only where
the insertion is nonzero. The only continuation cost is its log peak. -/
theorem activity (w : Window n) (B : Faces n) (hf : f.Valid) (hβ : 0 < f.β)
    {z t : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (C : HistoryRetention.Channel n f.β) (J : C(Field n × Field (doubleIndex n),ℝ))
    {r : ℝ} (hj : ∀ W V, |J (W,V)| ≤ Real.exp (2/10^11*f.both w B z W V))
    (cost : ∀ W V, J (W,V) ≠ 0 →
      TaylorNonneg f.β f.original f.original_pos f.marked V ∧
      TaylorNonneg f.β (f.generated z) (f.generated_pos z) B W ∧
      r ≤ (∑ p ∈ f.marked, plaquetteAction p V) + (∑ p ∈ B, plaquetteAction p W)) :
    (∫ p : Field n × Field (doubleIndex n),
      f.prior z p.2 * density n (4*f.β) p * Real.exp (t*f.secondDebit w B z p.1) *
        |J p| * C.K p.1) ≤
      Real.exp (peaks (doubleIndex n) f.β + peaks n f.β + C.p - (5/10^8)*f.β*(r/600)) := by
  have hpos (p : Field n × Field (doubleIndex n)) :=
    mul_pos (mul_pos (f.prior_pos z p.2) (density_pos n (4*f.β) p))
      (exp_pos (t*f.secondDebit w B z p.1))
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun p =>
    mul_nonneg (mul_nonneg (hpos p).le (abs_nonneg _)) (C.pos _).le)
    (integrable_const (Real.exp (peaks (doubleIndex n) f.β + peaks n f.β +
      C.p - (5/10^8)*f.β*(r/600)))) ?_).trans ?_
  case refine_2 => simp
  filter_upwards with ⟨W,V⟩
  by_cases hn : J (W,V) = 0
  · simp [hn,(exp_pos _).le]
  have hk := Real.log_le_log (C.pos W) (C.peak W)
  rw [log_exp] at hk
  have h0 := generatedCost_lower hβ.le V
    (L:=z*f.debit V + t*f.secondDebit w B z W + 2/10^11*f.both w B z W V +
      (5/10^8)*f.β*(r/600) - f.β*(4*softPenalty W V)) (fun U => by
        obtain ⟨he,hl,hr⟩ := cost W V hn
        have hmin : r/600 ≤ total W (U,V) := by
          linarith only [hr,f.marked_energy B W (U,V)]
        have h := f.restoration w B hf hβ hz ht W (U,V) he hl
        simp only [total] at h hmin
        linarith only [h,mul_le_mul_of_nonneg_left hmin hβ.le])
  change _ ≤ peaks (doubleIndex n) f.β - log (f.original V) at h0
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hj W V) (hpos (W,V)).le) (C.pos W).le).trans ?_
  rw [← log_le_log_iff (mul_pos (mul_pos (hpos (W,V)) (exp_pos _)) (C.pos W)) (exp_pos _),
    log_mul (mul_pos (hpos (W,V)) (exp_pos _)).ne' (C.pos W).ne',
    log_mul (hpos (W,V)).ne' (exp_pos _).ne',
    log_mul (mul_pos (f.prior_pos z V) (density_pos _ _ _)).ne' (exp_pos _).ne',
    log_mul (f.prior_pos z V).ne' (density_pos _ _ _).ne',prior_apply,
    log_mul (f.original_pos V).ne' (exp_pos _).ne',log_exp,log_exp,log_exp,log_exp]
  linarith only [h0,hk,(f.compare_kernel hβ W V).1]

end Restoration
end First
end Mettapedia.QuantumTheory.YangMills.WilsonRepeatedExtraction
