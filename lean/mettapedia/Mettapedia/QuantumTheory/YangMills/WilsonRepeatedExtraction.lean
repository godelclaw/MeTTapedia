import Mettapedia.QuantumTheory.YangMills.WilsonHolonomyMarginal
import Mettapedia.QuantumTheory.YangMills.WilsonHistoryRetention

/-!
# Consecutive extractions on the averaged Wilson history

The earlier patch change enters the density whose plaquette is measured
at the next scale. The same change is subtracted once when assigning
the history costs available to the new patches. All minimizations are
over the actual ordered-path history. The kernel partitions are retained
in the densities and are distinct from these classical costs.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Finset MeasureTheory Real
open scoped Classical Quaternion

namespace Mettapedia.QuantumTheory.YangMills.WilsonRepeatedExtraction

open StrongCouplingCrossing (Link Site Plaquette)
open WilsonDyadicGeometry SU2WilsonBlockPilot SU2WilsonAveragedBlock
open SU2WilsonAveragedClassical SU2WilsonAveragedKernel SU2WilsonAveragedPaths
open SU2WilsonAssembly.ScaleTwo (plaquetteAction plaquetteAction_gauge)
open WilsonCollectiveResponse WilsonCollectiveResponse.LocalRetention
open WilsonCollectiveResponse.ScoreProfile (History)
open WilsonBlockElimination (normalizedLaw)
open WilsonHolonomyMarginal (loop marginal logProfile fourthTaylor score)

variable {n : ℕ}

/-- The two index sets refer to sides twice and four times the terminal side
when the second extraction is followed by a terminal readout. -/
abbrev Faces (n : ℕ) := Finset (Plaquette 4 n)

structure First (n : ℕ) where
  β : ℝ
  N : ℕ
  r : ℕ
  marked : Faces (doubleIndex n)

namespace First

variable (f : First n)

def original := coupledDensity (doubleIndex n) 4 f.β

theorem original_pos : ∀ V, 0 < f.original V := coupled_pos f.β

def incoming := score f.original f.original_pos f.β

def box := cubes (doubleIndex n) f.N f.r

def share := 1 / (f.N : ℝ)^4

def debit := value f.β f.incoming f.marked -
  retained f.β f.incoming univ f.box (fun _ => f.share) f.marked

theorem debit_gauge (g : Site 4 (doubleIndex n) → SU2) (V : Field (doubleIndex n)) :
    f.debit (gaugeAct g V) = f.debit V := by
  simp only [debit,ContinuousMap.sub_apply,retained_gauge,value,ContinuousMap.coe_mk,
    plaquetteAction_gauge]

def prior (z : ℝ) :=
  patchDensity f.β f.incoming univ f.box (fun _ => f.share) f.marked z

theorem prior_apply (z : ℝ) (V : Field (doubleIndex n)) :
    f.prior z V = f.original V * Real.exp (z * f.debit V) := rfl

theorem prior_pos (z : ℝ) (V : Field (doubleIndex n)) : 0 < f.prior z V :=
  mul_pos (f.original_pos V) (exp_pos _)

theorem prior_gauge (z : ℝ) (g : Site 4 (doubleIndex n) → SU2) (V : Field (doubleIndex n)) :
    f.prior z (gaugeAct g V) = f.prior z V := by
  have he := SU2WilsonAveragedGauge.coarseDensity_gauge _ (4*f.β) (wilsonDensity _ f.β)
    (SU2WilsonAssembly.ScaleTwo.fineDensity_gauge _ f.β) g V
  rw [prior_apply,prior_apply,debit_gauge]
  simp only [original,coupledDensity,he]

/-- At zero tilt this is the physical second marginal. -/
def generated (z : ℝ) := coarseDensity n (4*f.β) (f.prior z)

theorem generated_pos (z : ℝ) : ∀ W, 0 < f.generated z W :=
  coarseDensity_pos _ _ _ (f.prior_pos z)

theorem generated_gauge (z : ℝ) (g : Site 4 n → SU2) (W : Field n) :
    f.generated z (gaugeAct g W) = f.generated z W :=
  SU2WilsonAveragedGauge.coarseDensity_gauge _ _ _ (f.prior_gauge z) g W

theorem physical : f.generated 0 = coarseDensity n (4*f.β) f.original := by
  have h : f.prior 0 = f.original := by ext V; simp [prior_apply]
  rw [generated,h]

theorem mass_identity (z : ℝ) (p : Plaquette 4 n) :
    (∫ g, marginal (f.generated z) p g) = ∫ V, f.original V * Real.exp (z * f.debit V) := by
  rw [WilsonHolonomyMarginal.integral_marginal,generated,partition_coarse]
  rfl

theorem generated_law (z : ℝ) (p : Plaquette 4 n) :
    (coarseLaw n (4*f.β) (f.prior z)).map (loop p) =
      normalizedLaw volume (marginal (f.generated z) p) :=
  WilsonHolonomyMarginal.map_loop _ (f.generated_pos z) _

/-- Remeasure the actual tilted law, including its Taylor coefficients. -/
def regenerated (z : ℝ) := score (f.generated z) (f.generated_pos z) f.β

theorem regenerated_eq (hβ : f.β ≠ 0) (z : ℝ) (p : Plaquette 4 n) (W : Field n) :
    let M := marginal (f.generated z) p
    let P := fourthTaylor (logProfile (f.generated z) (f.generated_pos z) f.β p)
    f.regenerated z p (f.β*plaquetteAction p W) =
      log (M 1) - log (M (loop p W)) - P (f.β*plaquetteAction p W) := by
  simp only [regenerated,score,ContinuousMap.sub_apply,
    WilsonHolonomyMarginal.logProfile_loop _ _ (f.generated_gauge z) hβ]

end First

/-- The first coordinate labels a translated first-scale cube, the
second a share of the original energy and the third a new link mismatch. -/
abbrev Item₂ (n : ℕ) :=
  Site 4 (doubleIndex n) ⊕ Item (doubleIndex n) ⊕ Link 4 n

def origin : Item₂ n → Site 4 n
  | .inl x => fun j => halfCoordinate n (x j)
  | .inr (.inl q) => fun j => halfCoordinate n (itemBase q j)
  | .inr (.inr l) => l.1

def spend : ℝ := 9999999/10000000

namespace First

variable (f : First n)

def Valid : Prop :=
  0 ≤ f.β ∧ Cover univ f.box (fun _ => f.share)

theorem cubes_valid (hβ : 0 ≤ f.β) (hN : 0 < f.N) (hr : 2000000*f.r ≤ f.N)
    (hside : f.N+2*f.r ≤ doubleIndex n+3) : f.Valid :=
  ⟨hβ,cubes_cover _ _ _ hN hr hside⟩

def paid (x : Site 4 (doubleIndex n)) :=
  value f.β f.incoming (f.marked ∩ (f.box x).faces) -
    correction (f.box x) f.β f.incoming f.marked

theorem paid_gauge (x : Site 4 (doubleIndex n)) (g : Site 4 (doubleIndex n) → SU2)
    (V : Field (doubleIndex n)) : f.paid x (gaugeAct g V) = f.paid x V := by
  simp only [paid,ContinuousMap.sub_apply,correction_gauge,value,ContinuousMap.coe_mk,
    plaquetteAction_gauge]

theorem paid_sum (hf : f.Valid) (V : Field (doubleIndex n)) :
    ∑ x, f.share * f.paid x V = f.debit V := by
  simp only [paid,ContinuousMap.sub_apply,mul_sub,sum_sub_distrib,debit,retained,
    ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]
  exact congrArg (· - _) (Cover.decompose _ _ _ hf.2 f.marked
    (fun p => f.incoming p (f.β*plaquetteAction p V)))

def available (q : Item (doubleIndex n)) : ℝ :=
  spend - 199997/200000 * load univ (fun x => (f.box x).items) (fun _ => f.share) q

theorem available_ge (hf : f.Valid) (q : Item (doubleIndex n)) :
    99/10000000 ≤ f.available q := by
  unfold available spend
  linarith only [hf.2.price q]

/-- Every part of the spent energy is debited on the same history on
which the first patch cost is evaluated. Units include β. -/
def balance (z : ℝ) (W : Field n) (ω : History n) : Item₂ n → ℝ
  | .inl x => f.share * (199997/200000*f.β*(∑ q ∈ (f.box x).items, energy ω.2 ω.1 q)
                            - z*f.paid x ω.2)
  | .inr (.inl q) => f.available q * f.β * energy ω.2 ω.1 q
  | .inr (.inr l) => spend * f.β * energy W ω.2 (.inr l)

theorem paid_le (hf : f.Valid) (x : Site 4 (doubleIndex n)) (ω : History n) :
    f.paid x ω.2 ≤ 199997/200000*f.β*∑ q ∈ (f.box x).items, energy ω.2 ω.1 q := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (liftPrice_le (f.box x).items ω.2 ω.1)
    (mul_nonneg (by norm_num) hf.1))
  let a := value f.β f.incoming (f.marked ∩ (f.box x).faces) ω.2
  let c := 199997/200000*f.β*liftPrice (f.box x).items ω.2
  change a - 21/20 * max (a - c) 0 ≤ c
  linarith only [le_max_left (a - c) 0, le_max_right (a - c) 0]

theorem balance_nonneg (hf : f.Valid) {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1)
    (W : Field n) (ω : History n) (i : Item₂ n) : 0 ≤ f.balance z W ω i := by
  rcases i with x|q|l
  · have hn := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 199997/200000) hf.1)
      (sum_nonneg (s:=(f.box x).items) fun q _ => energy_nonneg ω.2 ω.1 q)
    exact mul_nonneg (hf.2.nonneg x (mem_univ _))
      (sub_nonneg.mpr ((mul_le_mul_of_nonneg_left (f.paid_le hf x ω) hz.1).trans
        (mul_le_of_le_one_left hn hz.2)))
  · exact mul_nonneg (mul_nonneg (le_trans (by norm_num) (f.available_ge hf q)) hf.1)
      (energy_nonneg _ _ _)
  · exact mul_nonneg (mul_nonneg (by norm_num [spend]) hf.1) (energy_nonneg _ _ _)

def total (W : Field n) (ω : History n) :=
  classicalAction 4 ω.2 ω.1 + 4*softPenalty W ω.2

theorem balance_sum (hf : f.Valid) (z : ℝ) (W : Field n) (ω : History n) :
    ∑ i, f.balance z W ω i = spend * f.β * total W ω - z*f.debit ω.2 := by
  have he := weighted_sum univ (fun x => (f.box x).items) (fun _ => f.share)
    (energy ω.2 ω.1)
  have hc : (∑ x, f.balance z W ω (.inl x)) =
      199997/200000*f.β * (∑ q, load univ (fun x => (f.box x).items)
        (fun _ => f.share) q * energy ω.2 ω.1 q) - z*f.debit ω.2 := by
    rw [← he,← f.paid_sum hf, mul_sum,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    rw [balance]
    ring
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,hc,total,← sum_energy]
  have hq : (∑ q, f.balance z W ω (.inr (.inl q))) =
      spend*f.β*(∑ q, energy ω.2 ω.1 q) - 199997/200000*f.β *
      (∑ q, load univ (fun x => (f.box x).items) (fun _ => f.share) q *
        energy ω.2 ω.1 q) := by
    rw [mul_sum,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro q _
    rw [balance,available]
    ring
  have hl : (∑ l, f.balance z W ω (.inr (.inr l))) = spend*f.β*(4*softPenalty W ω.2) := by
    simp only [balance,energy,softPenalty,mul_sum]
  rw [hq,hl]
  ring

end First

/-- The window and its padded cost region are averaged with their
respective multiplicities. This avoids charging any item twice. -/
structure Window (n : ℕ) where
  side : ℕ
  margin : ℕ
  pos : 0 < side
  fits : side + 2*margin ≤ n+3

namespace Window
variable (w : Window n)

def portion : ℝ := 1/(w.side:ℝ)^4
def fraction : ℝ := 1/((w.side+2*w.margin:ℕ):ℝ)^4

lemma portion_pos : 0 < w.portion := by
  have := w.pos
  unfold portion
  positivity

lemma fraction_pos : 0 < w.fraction := by
  have := w.pos
  unfold fraction
  positivity

def items (x : Site 4 n) : Finset (Item₂ n) :=
  univ.filter (fun q => origin q - x ∈ siteBox n (w.side+2*w.margin) w.margin)

def faces (x : Site 4 n) : Faces n := (cubes n w.side w.margin x).faces

theorem weighted_items (e : Item₂ n → ℝ) :
    ∑ x, w.fraction*(∑ i ∈ w.items x, e i) = ∑ i, e i := by
  rw [weighted_sum univ w.items (fun _ => w.fraction) e]
  apply sum_congr rfl
  intro i _
  have hp : (0:ℝ) < ((w.side+2*w.margin:ℕ):ℝ) := by
    have := w.pos
    positivity
  have he (x : Site 4 n) : i ∈ w.items x ↔ origin i-x ∈ siteBox n
      (w.side+2*w.margin) w.margin := by simp [items]
  simp only [load,he,sum_const,nsmul_eq_mul,translates_card,siteBox_card _ _ _ w.fits,
    fraction]
  push_cast at hp ⊢
  field_simp

theorem weighted_faces (A : Faces n) (e : Plaquette 4 n → ℝ) :
    ∑ x, w.portion*(∑ p ∈ A ∩ w.faces x, e p) = ∑ p ∈ A, e p := by
  have he (x : Site 4 n) : (∑ p ∈ A ∩ w.faces x, e p) =
      ∑ p ∈ w.faces x, if p ∈ A then e p else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_comm]
  have hl (p : Plaquette 4 n) : load univ w.faces (fun _ => w.portion) p = 1 := by
    have hx (x : Site 4 n) : p ∈ w.faces x ↔ p.1-x ∈ siteBox n w.side 0 := by
      simp [faces,cubes]
    have hn : w.side ≤ n+3 := le_trans (Nat.le_add_right ..) w.fits
    have hp : (0:ℝ) < w.side := by exact_mod_cast w.pos
    simp only [load,hx,sum_const,nsmul_eq_mul,translates_card,siteBox_card n w.side 0 hn,
      portion]
    push_cast
    field_simp
  simp_rw [he]
  rw [weighted_sum univ w.faces (fun _ => w.portion) (fun p => if p ∈ A then e p else 0)]
  simp [hl]

end Window

namespace First

variable (f : First n)

private lemma continuous_charge {X : Type*} [TopologicalSpace X]
    {V : X → Field n} {U : X → Field (doubleIndex n)}
    (hV : Continuous V) (hU : Continuous U) (i : Item n) :
    Continuous (fun x => energy (V x) (U x) i) := by
  have he := (continuous_energy i).comp (hV.prodMk hU)
  exact he

theorem continuous_balance (z : ℝ) (i : Item₂ n) :
    Continuous (fun x : Field n × History n => f.balance z x.1 x.2 i) := by
  have hp : Continuous (fun x : Field n × History n => x.2.1) := by fun_prop
  have hm : Continuous (fun x : Field n × History n => x.2.2) := by fun_prop
  have ht : Continuous (fun x : Field n × History n => x.1) := by fun_prop
  have hc := continuous_charge (n:=doubleIndex n) hm hp
  have hd := continuous_charge (n:=n) ht hm
  rcases i with y|q|l
  · simp only [balance]
    apply continuous_const.mul
    apply Continuous.sub
    · exact continuous_const.mul
        (continuous_finsetSum (f:=fun i (x : Field n × History n) => energy x.2.2 x.2.1 i)
          (f.box y).items (fun i _ => hc i))
    · exact continuous_const.mul ((f.paid y).continuous.comp hm)
  · simp only [balance]
    exact continuous_const.mul (hc q)
  · simp only [balance]
    exact continuous_const.mul (hd (.inr l))

/-- The regional budget already incorporates the reciprocal multiplicity
of its padded support. -/
def region (w : Window n) (z : ℝ) (x : Site 4 n) : C(Field n × History n, ℝ) :=
  ⟨fun p => w.fraction * ∑ i ∈ w.items x, f.balance z p.1 p.2 i,
    continuous_const.mul (continuous_finsetSum _ fun i _ => f.continuous_balance z i)⟩

def budget (w : Window n) (z : ℝ) (x : Site 4 n) : C(Field n,ℝ) where
  toFun W := ⨅ ω, f.region w z x (W,ω)
  continuous_toFun := min_lipschitz.continuous.comp (f.region w z x).curry.continuous

theorem budget_le (w : Window n) (z : ℝ) (x : Site 4 n) (W : Field n) (ω : History n) :
    f.budget w z x W ≤ f.region w z x (W,ω) :=
  ciInf_le (isCompact_range ((f.region w z x).curry W).continuous).bddBelow ω

theorem le_budget (w : Window n) (z : ℝ) (x : Site 4 n) (W : Field n) {a : ℝ}
    (h : ∀ ω, a ≤ f.region w z x (W,ω)) : a ≤ f.budget w z x W := le_ciInf h

theorem budget_nonneg (w : Window n) (hf : f.Valid) {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1)
    (x : Site 4 n) (W : Field n) : 0 ≤ f.budget w z x W :=
  f.le_budget w z x W fun ω => mul_nonneg w.fraction_pos.le
    (sum_nonneg fun i _ => f.balance_nonneg hf hz W ω i)

theorem budget_sum (w : Window n) (hf : f.Valid) (z : ℝ) (W : Field n) (ω : History n) :
    ∑ x, f.budget w z x W ≤ spend * f.β * total W ω - z*f.debit ω.2 := by
  refine (sum_le_sum (s:=univ) (fun x _ => f.budget_le w z x W ω)).trans_eq ?_
  exact (w.weighted_items (f.balance z W ω)).trans (f.balance_sum hf z W ω)

private def liftGauge (g : Site 4 n → SU2) : Site 4 (doubleIndex n) → SU2 :=
  Function.extend (doubleSite (d:=4) (n:=n)) g (fun _ => 1)

private lemma liftGauge_restrict (g : Site 4 n → SU2) :
    (fun x => liftGauge g (doubleSite x)) = g :=
  funext (fun x => doubleSite_injective.extend_apply g (fun _ => 1) x)

private lemma lift_energy (g : Site 4 n → SU2) (V : Field n)
    (U : Field (doubleIndex n)) (i : Item n) :
    energy (gaugeAct g V) (gaugeAct (liftGauge g) U) i = energy V U i := by
  have he := energy_gauge (liftGauge g) V U i
  rw [liftGauge_restrict] at he
  exact he

def rotate (g : Site 4 n → SU2) (ω : History n) : History n :=
  (gaugeAct (liftGauge (liftGauge g)) ω.1, gaugeAct (liftGauge g) ω.2)

theorem balance_gauge (z : ℝ) (g : Site 4 n → SU2) (W : Field n)
    (ω : History n) (i : Item₂ n) :
    f.balance z (gaugeAct g W) (rotate g ω) i = f.balance z W ω i := by
  rcases i with y|q|l <;> simp only [balance,rotate,lift_energy,paid_gauge]

theorem budget_gauge (w : Window n) (z : ℝ) (x : Site 4 n)
    (g : Site 4 n → SU2) (W : Field n) :
    f.budget w z x (gaugeAct g W) = f.budget w z x W := by
  have h (u : Site 4 n → SU2) (V : Field n) :
      f.budget w z x (gaugeAct u V) ≤ f.budget w z x V := by
    refine f.le_budget w z x V fun ω =>
      (f.budget_le w z x _ (rotate u ω)).trans_eq ?_
    change w.fraction * (∑ i ∈ w.items x, f.balance z (gaugeAct u V) (rotate u ω) i) =
      w.fraction * (∑ i ∈ w.items x, f.balance z V ω i)
    simp only [balance_gauge]
  refine le_antisymm (h g W) ?_
  have hi : gaugeAct g⁻¹ (gaugeAct g W) = W := by
    ext1 l
    simp [WilsonDyadicGeometry.gaugeAct,mul_assoc]
  simpa only [hi] using h g⁻¹ (gaugeAct g W)

/-- The measured second scores are evaluated before any local cap. -/
def request (w : Window n) (B : Faces n) (z : ℝ) (x : Site 4 n) :=
  w.portion • value f.β (f.regenerated z) (B ∩ w.faces x)

def hold (w : Window n) (B : Faces n) (z : ℝ) (x : Site 4 n) : C(Field n,ℝ) :=
  ⟨fun W => max (f.request w B z x W - f.budget w z x W) 0,by fun_prop⟩

/-- Least correction under the local, common-lift test. -/
theorem hold_iff (w : Window n) (B : Faces n) (z : ℝ) (x : Site 4 n)
    (W : Field n) (r : ℝ) :
    f.hold w B z x W ≤ r ↔
      0 ≤ r ∧ ∀ ω, f.request w B z x W - r ≤ f.region w z x (W,ω) := by
  rw [hold,ContinuousMap.coe_mk,max_le_iff,sub_le_comm,and_comm]
  exact and_congr_right fun _ =>
    ⟨fun h ω => h.trans (f.budget_le w z x W ω),f.le_budget w z x W⟩

theorem hold_nonneg (w : Window n) (B : Faces n) (z : ℝ) (x : Site 4 n) (W : Field n) :
    0 ≤ f.hold w B z x W := le_max_right ..

theorem hold_zero (w : Window n) (B : Faces n) (z : ℝ) (x : Site 4 n) (W : Field n) :
    f.hold w B z x W = 0 ↔
      ∀ ω, f.request w B z x W ≤ f.region w z x (W,ω) := by
  rw [le_antisymm_iff,hold_iff]
  simp [f.hold_nonneg]

def secondDebit (w : Window n) (B : Faces n) (z : ℝ) :=
  value f.β (f.regenerated z) B - ∑ x, f.hold w B z x

theorem second_gauge (w : Window n) (B : Faces n) (z : ℝ)
    (g : Site 4 n → SU2) (W : Field n) :
    f.secondDebit w B z (gaugeAct g W) = f.secondDebit w B z W := by
  simp only [secondDebit,ContinuousMap.sub_apply,ContinuousMap.sum_apply,hold,
    ContinuousMap.coe_mk,request,ContinuousMap.smul_apply,budget_gauge,value,
    plaquetteAction_gauge]

theorem request_sum (w : Window n) (B : Faces n) (z : ℝ) (W : Field n) :
    ∑ x, f.request w B z x W = value f.β (f.regenerated z) B W :=
  w.weighted_faces B (fun p => f.regenerated z p (f.β*plaquetteAction p W))

theorem second_le (w : Window n) (B : Faces n) (z : ℝ) (W : Field n) :
    f.secondDebit w B z W ≤ ∑ x, f.budget w z x W := by
  rw [secondDebit,ContinuousMap.sub_apply,ContinuousMap.sum_apply,← request_sum,
    ← sum_sub_distrib]
  exact sum_le_sum fun x _ => sub_le_comm.mpr
    (le_max_left (f.request w B z x W-f.budget w z x W) 0)

/-- Both actual changes on the same history. The geometric hypotheses
on the cover do not depend on either the coefficients or the fields. -/
theorem joint_reserve (w : Window n) (B : Faces n) (hf : f.Valid)
    {z t : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (W : Field n) (ω : History n) :
    z*f.debit ω.2 + t*f.secondDebit w B z W ≤
      (1-1/10000000) * f.β * total W ω := by
  have hn := sum_nonneg (s:=univ) (fun x _ => f.budget_nonneg w hf hz x W)
  have he := (mul_le_mul_of_nonneg_left (f.second_le w B z W) ht.1).trans
    ((mul_le_of_le_one_left hn ht.2).trans (f.budget_sum w hf z W ω))
  unfold spend at he
  linarith only [he]

/-- Every residual item is nonnegative, so a later minimization can
use these amounts with the same permanent reserve. -/
def unused (w : Window n) (B : Faces n) (z t : ℝ) (W : Field n)
    (ω : History n) (x : Site 4 n) :=
  f.region w z x (W,ω) - t*(f.request w B z x W - f.hold w B z x W)

theorem unused_nonneg (w : Window n) (B : Faces n) (hf : f.Valid)
    {z t : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (W : Field n) (ω : History n) (x : Site 4 n) :
    0 ≤ f.unused w B z t W ω x := by
  have h := ((f.hold_iff w B z x W _).mp le_rfl).2 ω
  have hn := (f.budget_nonneg w hf hz x W).trans (f.budget_le w z x W ω)
  exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left h ht.1).trans
    (mul_le_of_le_one_left hn ht.2))

theorem unused_sum (w : Window n) (B : Faces n) (hf : f.Valid)
    (z t : ℝ) (W : Field n) (ω : History n) :
    ∑ x, f.unused w B z t W ω x =
      spend*f.β*total W ω - z*f.debit ω.2 - t*f.secondDebit w B z W := by
  simp only [unused,sum_sub_distrib,← mul_sum,request_sum,secondDebit,
    ContinuousMap.sub_apply,ContinuousMap.sum_apply]
  exact congrArg (· - _) ((w.weighted_items (f.balance z W ω)).trans (f.balance_sum hf z W ω))

/-- The two price tests are on each common lift. The small charges
share a total allowance, independent of how many there are. -/
theorem hold_zero_of_two (w : Window n) (B : Faces n) (hf : f.Valid)
    {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) (x : Site 4 n) (W : Field n)
    (A : Faces n) (hA : A ⊆ B ∩ w.faces x) (hcard : A.card ≤ 2)
    (hbig : ∀ ω p, p ∈ A → w.portion * f.regenerated z p (f.β*plaquetteAction p W) ≤
      47/100 * f.region w z x (W,ω))
    (hsmall : ∀ ω, w.portion * ∑ p ∈ (B ∩ w.faces x) \ A,
        f.regenerated z p (f.β*plaquetteAction p W) ≤ 1/20 * f.region w z x (W,ω)) :
    f.hold w B z x W = 0 := by
  apply (f.hold_zero w B z x W).mpr
  intro ω
  have hn := (f.budget_nonneg w hf hz x W).trans (f.budget_le w z x W ω)
  have he := sum_le_sum (s:=A) (hbig ω)
  rw [← mul_sum,sum_const,nsmul_eq_mul] at he
  have h := mul_le_mul_of_nonneg_right (show (A.card:ℝ) ≤ 2 by exact_mod_cast hcard)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 47/100) hn)
  simp only [request,ContinuousMap.smul_apply,value,ContinuousMap.coe_mk,smul_eq_mul]
  rw [← sum_sdiff hA,mul_add]
  linarith only [hn,he,h,hsmall ω]

theorem unchanged (w : Window n) (B : Faces n) (z : ℝ) (W : Field n)
    (h : ∀ x ω, f.request w B z x W ≤ f.region w z x (W,ω)) :
    f.secondDebit w B z W = ∑ p ∈ B, f.regenerated z p (f.β*plaquetteAction p W) := by
  have hh (x) := (f.hold_zero w B z x W).mpr (h x)
  rw [secondDebit,ContinuousMap.sub_apply,ContinuousMap.sum_apply,sum_eq_zero (fun x _ => hh x),sub_zero]
  rfl

end First

namespace First

open CompactTransferGap.IntegralKernel (integrable_continuous_fun)
open WilsonBlockElimination (expectation covariance)
open WilsonBoundaryResponse (logPartition hasDerivAt_logPartition)

variable (f : First (doubleIndex n)) (w : Window (doubleIndex n))
    (B : Faces (doubleIndex n))

def outgoing (z t : ℝ) : C(Field (doubleIndex n), ℝ) :=
  ⟨fun W => f.generated z W * Real.exp (t*f.secondDebit w B z W), by fun_prop⟩

theorem outgoing_pos (z t : ℝ) (W : Field (doubleIndex n)) : 0 < f.outgoing w B z t W :=
  mul_pos (f.generated_pos z W) (exp_pos _)

theorem outgoing_gauge (z t : ℝ) (g : Site 4 (doubleIndex n) → SU2)
    (W : Field (doubleIndex n)) :
    f.outgoing w B z t (gaugeAct g W) = f.outgoing w B z t W := by
  simp only [outgoing,ContinuousMap.coe_mk,generated_gauge,second_gauge]

def terminal (z t : ℝ) := coarseDensity n (4*f.β) (f.outgoing w B z t)

theorem terminal_pos (z t : ℝ) (R : Field n) : 0 < f.terminal w B z t R :=
  coarseDensity_pos _ _ _ (f.outgoing_pos w B z t) R

theorem terminal_gauge (z t : ℝ) (g : Site 4 n → SU2) (R : Field n) :
    f.terminal w B z t (gaugeAct g R) = f.terminal w B z t R :=
  SU2WilsonAveragedGauge.coarseDensity_gauge _ _ _ (f.outgoing_gauge w B z t) g R

theorem terminal_physical :
    f.terminal w B 0 0 = SU2WilsonAveragedChain.density n (4*f.β) 3
      (wilsonDensity (doubleIndex (doubleIndex n)) f.β) := by
  have h : f.outgoing w B 0 0 =
      coarseDensity (doubleIndex n) (4*f.β) f.original := by
    ext W
    simp [outgoing,physical]
  rw [terminal,h]
  rfl

theorem partition_terminal (z t : ℝ) :
    (∫ R, f.terminal w B z t R) =
      ∫ W, f.generated z W * Real.exp (t*f.secondDebit w B z W) :=
  partition_coarse _ _ _

/-- At fixed terminal field the intermediate variables are ordered
from the coarsest to the finest. The initial density already includes
the first normalized kernel. -/
abbrev Middle (n : ℕ) := Field (doubleIndex n) × Field (doubleIndex (doubleIndex n))

def base (R : Field n) : C(Middle n, ℝ) :=
  ⟨fun p => f.original p.2 * density (doubleIndex n) (4*f.β) p *
    density n (4*f.β) (R,p.1),by fun_prop⟩

def late (z : ℝ) : C(Middle n,ℝ) := ⟨fun p => f.secondDebit w B z p.1,by fun_prop⟩

def early : C(Middle n,ℝ) := ⟨fun p => f.debit p.2,by fun_prop⟩

def joint (R : Field n) (z t : ℝ) : C(Middle n, ℝ) :=
  ⟨fun p => f.base R p * Real.exp (z*f.early p + t*f.late w B z p), by fun_prop⟩

theorem joint_pos (R : Field n) (z t : ℝ) (p : Middle n) :
    0 < f.joint w B R z t p :=
  mul_pos (mul_pos (mul_pos (f.original_pos p.2) (density_pos _ _ _)) (density_pos _ _ _))
    (exp_pos _)

theorem joint_integral (R : Field n) (z t : ℝ) :
    (∫ p, f.joint w B R z t p) = f.terminal w B z t R := by
  have hi := integrable_continuous_fun volume (f.joint w B R z t).continuous
  refine (integral_prod _ hi).trans ?_
  change _ = ∫ W, ((∫ V, f.prior z V * density (doubleIndex n) (4*f.β) (W,V)) *
    Real.exp (t*f.secondDebit w B z W)) * density n (4*f.β) (R,W)
  simp_rw [← integral_mul_const]
  congr 1
  ext W
  congr 1
  ext V
  simp only [joint,base,early,late,ContinuousMap.coe_mk,prior_apply,exp_add]
  ring

def mixed (R : Field n) (z t : ℝ) :=
  -log (f.terminal w B z t R * f.terminal w B 0 0 R /
    (f.terminal w B z 0 R * f.terminal w B 0 t R))

theorem mixed_eq (R : Field n) (z t : ℝ) :
    f.mixed w B R z t =
      -logPartition volume (f.joint w B R z t) - logPartition volume (f.joint w B R 0 0) +
      logPartition volume (f.joint w B R z 0) + logPartition volume (f.joint w B R 0 t) := by
  have hn (a b) := (f.terminal_pos w B a b R).ne'
  simp only [mixed,logPartition,joint_integral,log_div (mul_ne_zero (hn _ _) (hn _ _))
    (mul_ne_zero (hn _ _) (hn _ _)),log_mul (hn _ _) (hn _ _)]
  ring

theorem log_derivative (R : Field n) (z t : ℝ) :
    HasDerivAt (fun u => logPartition volume (f.joint w B R z u))
      (expectation volume (f.joint w B R z t) (f.late w B z)) t := by
  have hc : Continuous (fun p : ℝ × Middle n => f.joint w B R z p.1 p.2) := by
    simp only [joint,ContinuousMap.coe_mk]
    fun_prop
  suffices hh : ∀ u p, HasDerivAt (fun r => f.joint w B R z r p)
      (-(-1) * (f.joint w B R z u p * f.late w B z p)) u by
    simpa using hasDerivAt_logPartition volume (-1) _ (fun _ => f.late w B z)
      hc (by fun_prop) hh t (f.joint_pos w B R z t)
  intro u p
  apply (((((hasDerivAt_id' u).mul_const (f.late w B z p)).const_add
    (z*f.early p)).exp).const_mul (f.base R p)).congr_deriv
  simp [joint,mul_assoc]

theorem mixed_derivative (R : Field n) (z t : ℝ) :
    HasDerivAt (f.mixed w B R z)
      (-expectation volume (f.joint w B R z t) (f.late w B z) +
        expectation volume (f.joint w B R 0 t) (f.late w B 0)) t := by
  simp_rw [funext (f.mixed_eq w B R z)]
  exact ((((f.log_derivative w B R z t).neg.sub_const _).add_const _).add
    (f.log_derivative w B R 0 t))

end First
end Mettapedia.QuantumTheory.YangMills.WilsonRepeatedExtraction
