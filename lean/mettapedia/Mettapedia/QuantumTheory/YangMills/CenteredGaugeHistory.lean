import Mettapedia.QuantumTheory.YangMills.CenteredGaugeAverage
import Mettapedia.QuantumTheory.YangMills.CenteredSectionHistory

/-!
# Gauge averaging with an arbitrary mark on a whole history

The levels share the gauges at retained sites. Integrating out a
finer history restores the invariance needed at the next level. This
permits a different normalized frame profile at every eliminated site
without changing the conditional expectation of an invariant mark.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.GaugeAverage

open CenteredConnectors CenteredWords Exterior CellGauge CellGauge.Trees
open SU2WilsonBlockPilot (SU2)

/-- The full links at intermediate and initial periods, with the
terminal field held as a separate argument. -/
def full : (n : Axis → ℕ) → [∀ i, NeZero (n i)] → Schedule → Reference
  | _, _, [] =>
    { Space := Unit
      prob := (inferInstance : IsProbabilityMeasure (Measure.dirac (PUnit.unit : Unit))) }
  | n, _, (k,_) :: a => Reference.cons (Config (dilate k n)) (full (dilate k n) a)

abbrev Chain (n : Axis → ℕ) [∀ i, NeZero (n i)] (a : Schedule) := (full n a).Space

def Profiles : (Axis → ℕ) → Schedule → Type
  | _, [] => Unit
  | n, (k,_) :: a => Rules k n × Profiles (dilate k n) a

def terminal : (n : Axis → ℕ) → (a : Schedule) →
    (Box (periods n a) → SU2) → (Box n → SU2)
  | _, [], g => g
  | n, (k,_) :: a, g => terminal (dilate k n) a g ∘ anchor k n

def move : (n : Axis → ℕ) → [∀ i, NeZero (n i)] → (a : Schedule) →
    (Box (periods n a) → SU2) → Chain n a → Chain n a
  | _, _, [], _, y => y
  | n, _, (k,_) :: a, g, y =>
    (gauge (unit _) (terminal (dilate k n) a g) y.1, move (dilate k n) a g y.2)

def weights : (n : Axis → ℕ) → [∀ i, NeZero (n i)] → (a : Schedule) →
    Profiles n a → Chain n a → ℝ
  | _, _, [], _, _ => 1
  | n, _, (k,_) :: a, q, y =>
    weight (n := n) (k := k) q.1 y.1 * weights (dilate k n) a q.2 y.2

variable {n : Axis → ℕ} [∀ i, NeZero (n i)] {a : Schedule}

theorem terminal_surjective (n : Axis → ℕ) [∀ i, NeZero (n i)] (a : Schedule) :
    Function.Surjective (terminal n a) := by
  induction a generalizing n with
  | nil => exact fun g => ⟨g,rfl⟩
  | cons u a ih =>
    rcases u with ⟨k,s⟩
    intro f
    obtain ⟨g,hg⟩ := ih (dilate k n) (f ∘ parent k n)
    exact ⟨g,by funext x; simp [terminal,hg,parent_anchor]⟩

theorem preserving_move (n : Axis → ℕ) [∀ i, NeZero (n i)] (a : Schedule)
    (g : Box (periods n a) → SU2) : MeasurePreserving (move n a g) volume volume := by
  induction a generalizing n with
  | nil => exact MeasurePreserving.id _
  | cons u a ih =>
    rcases u with ⟨k,s⟩
    exact (gauge_preserving (terminal (dilate k n) a g)).prod (ih (dilate k n) g)

theorem measurable_weights (q : Profiles n a) : Measurable (weights n a q) := by
  induction a generalizing n with
  | nil => exact measurable_const
  | cons u a ih =>
    rcases u with ⟨k,s⟩
    exact ((continuous_weight (k := k) (n := n) q.1).measurable.comp measurable_fst).mul
      ((ih q.2).comp measurable_snd)

theorem bounded_weights (q : Profiles n a) : ∃ C, ∀ y, ‖weights n a q y‖ ≤ C := by
  induction a generalizing n with
  | nil => exact ⟨1,fun _ => (norm_one (α := ℝ)).le⟩
  | cons u a ih =>
    rcases u with ⟨k,s⟩
    obtain ⟨A,hA⟩ := isCompact_univ.exists_bound_of_continuousOn
      (continuous_weight (k := k) (n := n) q.1).continuousOn
    obtain ⟨B,hB⟩ := ih q.2
    refine ⟨A*B,fun y => ?_⟩
    rw [weights,norm_mul]
    exact mul_le_mul (hA y.1 (Set.mem_univ _)) (hB y.2) (norm_nonneg _)
      ((norm_nonneg _).trans (hA y.1 (Set.mem_univ _)))

theorem weights_integrable (q : Profiles n a) {F : Chain n a → ℝ} (hf : Integrable F) :
    Integrable fun y => weights n a q y * F y := by
  obtain ⟨C,hC⟩ := bounded_weights q
  exact hf.bdd_mul (measurable_weights q).aestronglyMeasurable (ae_of_all _ hC)

def Invariant (F : Chain n a → ℝ) :=
  ∀ g, terminal n a g = 1 → ∀ y, F (move n a g y) = F y

private theorem last_layer {k : ℕ} {s : ℝ} {a : Schedule}
    (q : Profiles n ((k,s)::a)) (F : Chain n ((k,s)::a) → ℝ)
    (hm : Measurable F) (hf : Integrable F) (hi : Invariant (n := n) (a := (k,s)::a) F) :
    (∫ U : Config (dilate k n), weight (n := n) (k := k) q.1 U *
        ∫ y : Chain (dilate k n) a, F (U,y)) = ∫ y, F y := by
  let J := fun U : Config (dilate k n) => ∫ y : Chain (dilate k n) a, F (U,y)
  have he (f : Box (dilate k n) → SU2) (h : ∀ x, f (anchor k n x) = 1) (U) :
      J (gauge (unit _) f U) = J U := by
    obtain ⟨g,rfl⟩ := terminal_surjective (dilate k n) a f
    have hg : terminal n ((k,s)::a) g = 1 := funext h
    let V := gauge (unit _) (terminal (dilate k n) a g) U
    have hV := (hm.comp ((measurable_const (a := V)).prodMk
      (measurable_id (α := Chain (dilate k n) a)))).stronglyMeasurable
    have hr := preserving_move (dilate k n) a g
    have hh := integral_map_of_stronglyMeasurable (μ := volume) hr.measurable hV
    rw [hr.map_eq] at hh
    exact hh.trans (integral_congr_ae (ae_of_all _ fun y => hi g hg (U,y)))
  have hj : Measurable J := hm.stronglyMeasurable.integral_prod_right'.measurable
  exact (insert (k := k) (n := n) q.1 hj hf.integral_prod_left he).trans (integral_prod F hf).symm

/-- Exact on each invariant sector, also when the mark reads the
whole history and changes sign. -/
theorem simultaneous (q : Profiles n a) (F : Chain n a → ℝ)
    (hm : Measurable F) (hf : Integrable F) (hi : Invariant (n := n) (a := a) F) :
    (∫ y, weights n a q y * F y) = ∫ y, F y := by
  induction a generalizing n with
  | nil => simp only [weights,one_mul]
  | cons u a ih =>
    rcases u with ⟨k,s⟩
    refine (integral_prod _ (weights_integrable q hf)).trans ?_
    refine Eq.trans ?_ (last_layer (k := k) (s := s) (a := a) q F hm hf hi)
    refine integral_congr_ae ?_
    filter_upwards [hf.prod_right_ae] with U hU
    simp only [weights,mul_assoc,integral_const_mul]
    refine congrArg (_ * ·) (ih q.2 (fun y => F (U,y))
      (hm.comp (measurable_const.prodMk measurable_id)) hU ?_)
    intro g hg y
    have h0 : terminal n ((k,s)::a) g = 1 := by funext x; simp [terminal,hg]
    have h := hi g h0 (U,y)
    have ht : gauge (unit (dilate k n)) (1 : Box (dilate k n) → SU2) U = U := by
      funext l; simp [CenteredWords.gauge]
    simpa only [move,hg,ht] using h

/-- The input density can already be the result of earlier integrations. -/
def joint (β : ℝ) (p : Schedule) : (n : Axis → ℕ) → [∀ i, NeZero (n i)] → (a : Schedule) →
    Config n → Chain n a → ℝ
  | n, _, [], V, _ => evolve β n p V
  | n, _, (k,s)::a, V, y =>
    (rectangle k n).density s (V,y.1) * joint β p (dilate k n) a y.1 y.2

theorem joint_move (β : ℝ) (p : Schedule) (g : Box (periods n a) → SU2)
    (V : Config n) (y : Chain n a) :
    joint β p n a (gauge (unit _) (terminal n a g) V) (move n a g y) = joint β p n a V y := by
  induction a generalizing n with
  | nil => exact evolve_gauge β n p g V
  | cons u a ih =>
    rcases u with ⟨k,s⟩
    exact congrArg₂ (· * ·)
      ((rectangle k n).density_gauge s (terminal (dilate k n) a g) y.1 V)
      (ih (n := dilate k n) g y.1 y.2)

theorem measurable_joint (β : ℝ) (p : Schedule) (n : Axis → ℕ) [∀ i, NeZero (n i)]
    (a : Schedule) : Measurable (Function.uncurry (joint β p n a)) := by
  induction a generalizing n with
  | nil => exact (evolve β n p).continuous.measurable.comp measurable_fst
  | cons u a ih =>
    rcases u with ⟨k,s⟩
    exact (((rectangle k n).density s).continuous.measurable.comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
      ((ih (dilate k n)).comp measurable_snd)

theorem bounded_joint (β : ℝ) (p : Schedule) (n : Axis → ℕ) [∀ i, NeZero (n i)]
    (a : Schedule) : ∃ C, ∀ V y, ‖joint β p n a V y‖ ≤ C := by
  induction a generalizing n with
  | nil =>
    obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn (evolve β n p).continuous.continuousOn
    exact ⟨C, fun V _ => hC V (Set.mem_univ _)⟩
  | cons u a ih =>
    rcases u with ⟨k,s⟩
    obtain ⟨A,hA⟩ := isCompact_univ.exists_bound_of_continuousOn
      ((rectangle k n).density s).continuous.continuousOn
    obtain ⟨B,hB⟩ := ih (dilate k n)
    refine ⟨A*B,fun V y => ?_⟩
    rw [joint,norm_mul]
    exact mul_le_mul (hA (V,y.1) (Set.mem_univ _)) (hB y.1 y.2) (norm_nonneg _)
      ((norm_nonneg _).trans (hA (V,y.1) (Set.mem_univ _)))

theorem joint_integrable (β : ℝ) (p : Schedule) (a : Schedule) (V : Config n) :
    Integrable (joint β p n a V) := by
  obtain ⟨C,hC⟩ := bounded_joint β p n a
  exact Integrable.of_bound ((measurable_joint β p n a).comp
    ((measurable_const (a := V)).prodMk measurable_id)).aestronglyMeasurable C (ae_of_all _ (hC V))

theorem integral_joint (β : ℝ) (p a : Schedule) (V : Config n) :
    (∫ y, joint β p n a V y) = evolve β n (a++p) V := by
  induction a generalizing n with
  | nil => simp [joint]
  | cons u a ih =>
    rcases u with ⟨k,s⟩
    refine (integral_prod _ (joint_integrable β p ((k,s)::a) V)).trans ?_
    change _ = ∫ U, evolve β (dilate k n) (a++p) U * (rectangle k n).density s (V,U)
    simp only [joint,integral_const_mul,ih]
    exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

theorem invariant_joint (β : ℝ) (p a : Schedule) (V : Config n) :
    Invariant (n := n) (a := a) (joint β p n a V) := by
  intro g hg y
  have ht : gauge (unit n) (1 : Box n → SU2) V = V := by
    funext l; simp [CenteredWords.gauge]
  simpa only [hg,ht] using joint_move β p g V y

theorem inserted_joint (β : ℝ) (p : Schedule) (q : Profiles n a) (V : Config n) :
    (∫ y, weights n a q y * joint β p n a V y) = evolve β n (a++p) V := by
  refine (simultaneous q (joint β p n a V) ?_ (joint_integrable β p a V)
    (invariant_joint β p a V)).trans (integral_joint β p a V)
  exact (measurable_joint β p n a).comp (measurable_const.prodMk measurable_id)

/-- The denominator is strictly positive even when some site
profiles have compact support inside a proper chart. -/
theorem conditional_mark (β : ℝ) (p : Schedule) (q : Profiles n a) (V : Config n)
    (F : Chain n a → ℝ) (hm : Measurable F) (hf : Integrable F)
    (hi : Invariant (n := n) (a := a) F) :
    0 < (∫ y, weights n a q y * joint β p n a V y) ∧
    (∫ y, weights n a q y * joint β p n a V y * F y) /
      (∫ y, weights n a q y * joint β p n a V y) =
      (∫ y, joint β p n a V y * F y) / evolve β n (a++p) V := by
  rw [inserted_joint]
  refine ⟨evolve_pos ..,congrArg (· / _) ?_⟩
  simp only [mul_assoc]
  have h : Measurable (joint β p n a V) :=
    (measurable_joint β p n a).comp (measurable_const.prodMk measurable_id)
  obtain ⟨C,hC⟩ := bounded_joint β p n a
  refine simultaneous q _ (h.mul hm)
    (hf.bdd_mul h.aestronglyMeasurable (ae_of_all _ (hC V))) ?_
  intro g hg y
  exact congrArg₂ (· * ·) (invariant_joint β p a V g hg y) (hi g hg y)

/-- Terminal anchors, viewed as sites of the initial lattice. -/
def rootsOf : (n : Axis → ℕ) → (a : Schedule) → Box n → Box (periods n a)
  | _, [], x => x
  | n, (k,_) :: a, x => rootsOf (dilate k n) a (anchor k n x)

omit [∀ i, NeZero (n i)] in
theorem terminal_eq (n : Axis → ℕ) (a : Schedule) (g : Box (periods n a) → SU2) :
    terminal n a g = g ∘ rootsOf n a := by
  induction a generalizing n with
  | nil => rfl
  | cons u a ih =>
    rcases u with ⟨k,s⟩
    funext x
    exact congrFun (ih (dilate k n) g) (anchor k n x)

def fixRoots (n : Axis → ℕ) (a : Schedule) (g : Box (periods n a) → SU2)
    (x : Box (periods n a)) : SU2 :=
  if x ∈ Set.range (rootsOf n a) then 1 else g x

omit [∀ i, NeZero (n i)] in
theorem terminal_fixRoots (n : Axis → ℕ) (a : Schedule) (g : Box (periods n a) → SU2) :
    terminal n a (fixRoots n a g) = 1 := by
  rw [terminal_eq]
  exact funext fun x => ite_eq_left ⟨x,rfl⟩

omit [∀ i, NeZero (n i)] in
theorem fixRoots_mul {g h : Box (periods n a) → SU2} (hh : terminal n a h = 1) :
    fixRoots n a (g * h) = fixRoots n a g * h := by
  rw [terminal_eq] at hh
  funext x
  by_cases hx : x ∈ Set.range (rootsOf n a)
  · obtain ⟨z,rfl⟩ := hx
    have hz : h (rootsOf n a z) = 1 := congrFun hh z
    simp [fixRoots,hz]
  · simp [fixRoots,hx]

theorem move_mul (n : Axis → ℕ) [∀ i, NeZero (n i)] (a : Schedule)
    (g h : Box (periods n a) → SU2) (y : Chain n a) :
    move n a g (move n a h y) = move n a (g * h) y := by
  induction a generalizing n with
  | nil => rfl
  | cons u a ih =>
    rcases u with ⟨k,s⟩
    change Box (periods (dilate k n) a) → SU2 at g h
    refine Prod.ext ?_ (ih (dilate k n) g h y.2)
    have ht : terminal (dilate k n) a (g * h) =
        terminal (dilate k n) a g * terminal (dilate k n) a h := by
      simp only [terminal_eq]
      rfl
    exact (gauge_compose (terminal (dilate k n) a g) (terminal (dilate k n) a h) y.1).trans
      (congrArg (fun f => gauge (unit _) f y.1) ht.symm)

theorem measurable_move (n : Axis → ℕ) [∀ i, NeZero (n i)] (a : Schedule) :
    Measurable (Function.uncurry (move n a)) := by
  induction a generalizing n with
  | nil => exact measurable_snd
  | cons u a ih =>
    rcases u with ⟨k,s⟩
    refine Measurable.prodMk ?_ ((ih (dilate k n)).comp (measurable_fst.prodMk
      (measurable_snd.comp measurable_snd)))
    apply measurable_pi_lambda
    intro l
    change Measurable fun z : (Box (periods (dilate k n) a) → SU2) ×
        Config (dilate k n) × Chain (dilate k n) a =>
      gauge (unit _) (terminal (dilate k n) a z.1) z.2.1 l
    simp only [CenteredWords.gauge,terminal_eq,Function.comp_apply]
    fun_prop

def raw (n : Axis → ℕ) [∀ i, NeZero (n i)] (a : Schedule) (g : Box (periods n a) → SU2) :=
  move n a (fixRoots n a g)

theorem measurable_raw (n : Axis → ℕ) [∀ i, NeZero (n i)] (a : Schedule) :
    Measurable (Function.uncurry (raw n a)) := by
  have hm : Measurable (fixRoots n a) := by
    apply measurable_pi_lambda
    intro x
    unfold fixRoots
    split_ifs <;> fun_prop
  exact (measurable_move n a).comp ((hm.comp measurable_fst).prodMk measurable_snd)

def restore (n : Axis → ℕ) [∀ i, NeZero (n i)] (a : Schedule)
    (F : Chain n a → ℝ) (y : Chain n a) : ℝ := ∫ g, F (raw n a g y)

theorem invariant_restore (F : Chain n a → ℝ) :
    Invariant (n := n) (a := a) (restore n a F) := by
  intro h hh y
  have he (g) : raw n a g (move n a h y) = raw n a (g * h) y := by
    rw [raw,raw,move_mul,fixRoots_mul hh]
  simp only [restore,he]
  exact integral_mul_right_eq_self (μ := (volume : Measure (Box (periods n a) → SU2)))
    (fun g => F (raw n a g y)) h

theorem measurable_restore (F : Chain n a → ℝ) (hm : Measurable F) :
    Measurable (restore n a F) :=
  (hm.comp (measurable_raw n a)).stronglyMeasurable.integral_prod_left'.measurable

theorem integrable_raw (F : Chain n a → ℝ) (hf : Integrable F) :
    Integrable (F ∘ Function.uncurry (raw n a)) := by
  let G := Box (periods n a) → SU2
  have he := (MeasurePreserving.id (volume : Measure G)).skew_product
    (g := raw n a) (μc := volume) (μd := volume) (measurable_raw n a)
    (ae_of_all _ fun g => (preserving_move n a (fixRoots n a g)).map_eq)
  exact he.integrable_comp_of_integrable (hf.comp_snd (volume : Measure G))

theorem integral_restore (F : Chain n a → ℝ) (hm : Measurable F) (hf : Integrable F) :
    (∫ y, restore n a F y) = ∫ y, F y := by
  have he (g) : (∫ y, F (raw n a g y)) = ∫ y, F y := by
    have hr := preserving_move n a (fixRoots n a g)
    have hh := integral_map_of_stronglyMeasurable (μ := volume) hr.measurable hm.stronglyMeasurable
    rw [hr.map_eq] at hh
    exact hh.symm
  have h := integral_integral_swap (μ := volume) (ν := volume)
    (f := fun g y => F (raw n a g y)) (integrable_raw F hf)
  simpa only [he,restore,integral_const,probReal_univ,one_smul] using h.symm

/-- Raw link observations use a common fresh Haar frame at every
occurrence of the same initial site, fixed at the terminal anchors.
There is no gauge invariance condition on the observation. -/
theorem conditional_raw (β : ℝ) (p : Schedule) (q : Profiles n a) (V : Config n)
    (F : Chain n a → ℝ) (hm : Measurable F) (hf : Integrable F) :
    (∫ y, weights n a q y * joint β p n a V y * restore n a F y) /
      (∫ y, weights n a q y * joint β p n a V y) =
      (∫ y, joint β p n a V y * F y) / evolve β n (a++p) V := by
  have h := (conditional_mark β p q V (restore n a F) (measurable_restore F hm)
    (integrable_raw F hf).integral_prod_right (invariant_restore F)).2
  refine h.trans (congrArg (· / _) ?_)
  have hj : Measurable (joint β p n a V) :=
    (measurable_joint β p n a).comp (measurable_const.prodMk measurable_id)
  obtain ⟨C,hC⟩ := bounded_joint β p n a
  refine Eq.trans ?_ (integral_restore _ (hj.mul hm)
    (hf.bdd_mul hj.aestronglyMeasurable (ae_of_all _ (hC V))))
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have he (g) : joint β p n a V (raw n a g y) = joint β p n a V y :=
    invariant_joint β p a V _ (terminal_fixRoots n a g) y
  simp only [restore,he,integral_const_mul]

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.GaugeAverage
