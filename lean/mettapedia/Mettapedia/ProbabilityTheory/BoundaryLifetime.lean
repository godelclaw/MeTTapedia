import Mettapedia.ProbabilityTheory.RankedTransition

/-!
# Two-sided lifetime of a boundary state

A surviving draw can have several possible locations of its parent.
If all long transitions have the same location in the middle, there is
a bounded positive test on the present state that discounts every other
location. The test uses possible histories in both directions. Infinite
histories are allowed.

The one-step estimate includes a rare failure of the local test and
a measure on exterior records integrated in the reverse direction.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Finset
open scoped Classical

namespace Mettapedia.ProbabilityTheory.BoundaryLifetime
open RankedTransition BoundaryPropagation

variable {S D : Type*} (R : S → S → Prop) {h : ℕ} {x y : S}

private lemma shorten {n : ℕ} {z : S} (e : canRun R (n+1) z) : canRun R n z := by
  induction n generalizing z with
  | zero => exact True.intro
  | succ n ih =>
    obtain ⟨w,ha,hb⟩ := e
    exact ⟨w,ha,ih hb⟩

theorem extend (e : R x y) (h : ℕ) :
    min h (rank R h y + 1) ≤ rank R h x := by
  have he : canRun R (rank R h y + 1) x := ⟨y,e,rank_run R h y⟩
  have hc : canRun R (min h (rank R h y + 1)) x := by
    rcases (rank_le R h y).eq_or_lt with ha | ha
    · rw [ha] at he ⊢
      rw [min_eq_left (Nat.le_succ h)]
      exact shorten R he
    · rwa [min_eq_right ha]
  exact Finset.le_sup_of_le (b := min h (rank R h y + 1))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le (min_le_left _ _))) (by simp [hc])

/-- The progress variable is largest where a long past is possible but
the state has little remaining lifetime. -/
def progress (h : ℕ) (x : S) := h + rank (flip R) h x - rank R h x

theorem progress_le (h : ℕ) (x : S) : progress R h x ≤ 2*h := by
  unfold progress
  have := rank_le (flip R) h x
  omega

theorem advances (e : R x y) (h : ℕ) :
    progress R h x ≤ progress R h y ∧
    (progress R h x = progress R h y →
      canRun (flip R) h x ∧ canRun R h y) := by
  have h₁ := extend R e h
  have h₂ := extend (flip R) (x := y) (y := x) e h
  have h₃ := rank_le R h y
  have h₄ := rank_le (flip R) h x
  have h₅ := rank_le R h x
  unfold progress
  refine ⟨by omega, fun he => ?_⟩
  constructor
  · exact (show rank (flip R) h x = h by omega) ▸ rank_run (flip R) h x
  · exact (show rank R h y = h by omega) ▸ rank_run R h y

def test (h : ℕ) (a : ℝ) (x : S) := a ^ progress R h x

theorem test_mem {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (h : ℕ) (x : S) :
    test R h a x ∈ Set.Icc (a^(2*h)) 1 :=
  ⟨pow_le_pow_of_le_one ha.1 ha.2 (progress_le R h x), pow_le_one₀ ha.1 ha.2⟩

theorem measurable_test [TopologicalSpace S] [CompactSpace S]
    [MeasurableSpace S] [OpensMeasurableSpace S]
    (hc : IsClosed {p : S × S | R p.1 p.2}) (h : ℕ) (a : ℝ) :
    Measurable (test R h a) := by
  have hr : IsClosed {p : S × S | flip R p.1 p.2} := hc.preimage continuous_swap
  exact measurable_const.pow
    ((measurable_const.add (measurable_rank (flip R) hr h)).sub (measurable_rank R hc h))

/-- A change of frame can lift in either direction and can depend on the edge. -/
def Lifts (G : S → S → Prop) : Prop :=
  ∀ x x', G x x' → ∀ y, R x y → ∃ y', R x' y' ∧ G y y'

private theorem rank_le_of_lifts {G : S → S → Prop} (hl : Lifts R G) (hg : G x y) (h : ℕ) :
    rank R h x ≤ rank R h y := by
  have he (n : ℕ) {u v} (hu : G u v) (hw : canRun R n u) : canRun R n v := by
    induction n generalizing u v with
    | zero => exact True.intro
    | succ n ih =>
      obtain ⟨z,hz,hr⟩ := hw
      obtain ⟨w,hw,hg'⟩ := hl _ _ hu z hz
      exact ⟨w,hw,ih hg' hr⟩
  exact Finset.le_sup_of_le (b := rank R h x)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le (rank_le R h x)))
    (by simp [he _ hg (rank_run R h x)])

theorem invariant {G : S → S → Prop} (hf : Lifts R G) (hb : Lifts (flip R) G)
    (hxy : G x y) (hyx : G y x) (h : ℕ) (a : ℝ) : test R h a x = test R h a y := by
  have he {A : S → S → Prop} (hl : Lifts A G) : rank A h x = rank A h y :=
    le_antisymm (rank_le_of_lifts A hl hxy h) (rank_le_of_lifts A hl hyx h)
  simp only [test,progress,he hf,he hb]

variable (E : D → S → S → Prop) (o : D)

/-- An edge of a chain with h predecessors and h successors must have label o. -/
def Middle (h : ℕ) : Prop :=
  ∀ d u v, E d u v → canRun (flip R) h u → canRun R h v → d = o

def price (a : ℝ) (d : D) : ℝ := if d = o then 1 else a

theorem discount {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (hc : Middle R E o h)
    {d : D} (he : E d x y) (hr : R x y) :
    test R h a y ≤ price o a d * test R h a x := by
  obtain ⟨hm,hs⟩ := advances R hr h
  unfold price test
  split
  · rw [one_mul]
    exact pow_le_pow_of_le_one ha.1 ha.2 hm
  · rename_i hn
    have hh : progress R h x < progress R h y :=
      hm.lt_of_ne (fun heq => hn (hc d x y he (hs heq).1 (hs heq).2))
    rw [← pow_succ']
    exact pow_le_pow_of_le_one ha.1 ha.2 hh


variable {X Y Ω : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Ω] {ν : Measure Ω}

/-- At a given exterior record, a good update must follow the relation
only when the terminal state survives. -/
def Good (P : Draw X Y ν) (start : X → S) (finish : Y → S)
    (live : Set Y) (d : D) (ε : ℝ) : Prop :=
  ∀ x, P.Preserves {x}
    {y | y ∈ live → R (start x) (finish y) ∧ E d (start x) (finish y)} (1-ε)

lemma price_mem {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (d : D) :
    price o a d ∈ Set.Icc (0:ℝ) 1 := by
  unfold price
  split
  · exact ⟨zero_le_one,le_rfl⟩
  exact ha

theorem pull {P : Draw X Y ν} {start : X → S} {finish : Y → S}
    {live : Set Y} {d : D} {a ε : ℝ} (hc : Middle R E o h)
    (ha : 0 < a) (ha' : a ≤ 1) (hε : 0 ≤ ε)
    (hg : Good R E P start finish live d ε)
    {G : Y → Y → Prop} {f : Y → ℝ} (hf : Test G f)
    (ho : ∀ y, f y ≤ live.indicator (test R h a ∘ finish) y) (x : X) :
    P.pull f x ≤ (price o a d + ε / a^(2*h)) * test R h a (start x) := by
  have ha₁ : a ∈ Set.Icc (0:ℝ) 1 := ⟨ha.le,ha'⟩
  have ht := test_mem R ha₁ h (start x)
  have hc' := price_mem o ha₁ d
  let w := price o a d * test R h a (start x)
  have hw : w ∈ Set.Icc (0:ℝ) 1 :=
    ⟨mul_nonneg hc'.1 ((pow_nonneg ha.le _).trans ht.1),
      mul_le_one₀ hc'.2 ((pow_nonneg ha.le _).trans ht.1) ht.2⟩
  have hv : P.pull f x ≤ 1 - (1-ε)*(1-w) := by
    refine P.pull_le (hg x) hf (sub_nonneg.mpr hw.2) (fun y hy => ?_) (Set.mem_singleton x)
    rw [sub_sub_cancel]
    refine (ho y).trans ?_
    by_cases hyl : y ∈ live
    · rw [Set.indicator_of_mem hyl]
      exact discount R E o ha₁ hc (hy hyl).2 (hy hyl).1
    rw [Set.indicator_of_notMem hyl]
    exact hw.1
  have hj : ε ≤ (ε / a^(2*h)) * test R h a (start x) := by
    calc
      _ = ε / a^(2*h) * a^(2*h) := (div_mul_cancel₀ _ (pow_pos ha _).ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left ht.1 (by positivity)
  rw [add_mul]
  change _ ≤ w + _
  linarith only [hv,hj,mul_nonneg hε hw.1]

section Exterior

variable {A : Type*} [MeasurableSpace A] {B : Measure A} [IsFiniteMeasure B]
    {σ : A → ℝ} {σ' L Q c : ℝ}

theorem shift (hL : 1 ≤ L) (hQ : 0 ≤ Q) (hc : 0 ≤ c)
    (hi : Integrable σ B) (hB : B.real Set.univ ≤ 1/2 + Q*σ')
    (hσ : ∫ z, σ z ∂B ≤ L * σ') :
    ∫ z, c + σ z ∂B ≤ (L + c * Q) * (c + σ') := by
  rw [integral_add (integrable_const _) hi,integral_const,smul_eq_mul]
  nlinarith only [hσ,mul_le_mul_of_nonneg_right hB hc,mul_le_mul_of_nonneg_right hL hc,
    mul_nonneg (sq_nonneg c) hQ,hc]

/-- Supply the positive comparison on invariant tests at a fixed output
exterior. The envelope is uniform in the input exterior, but its weight
is integrated with the actual record law before bounding the result. -/
theorem one_step {P : A → Draw X Y ν} {μ : A → Measure X}
    [∀ z, IsFiniteMeasure (μ z)] {μ' : Measure Y}
    {start : A → X → S} {finish : Y → S} {live : Set Y}
    {d : D} {a ε M : ℝ} {G : Y → Y → Prop}
    (hm : Middle R E o h)
    (ha : 0 < a) (ha' : a ≤ 1) (hε : 0 ≤ ε) (hM : 0 ≤ M)
    (hg : ∀ z, Good R E (P z) (start z) finish live d ε)
    (hL : 1 ≤ L) (hQ : 0 ≤ Q) (hc : 0 ≤ c)
    (hi : Integrable σ B) (hB : B.real Set.univ ≤ 1/2 + Q*σ')
    (hσ : ∫ z, σ z ∂B ≤ L * σ')
    (ht : ∀ z, Measurable (test R h a ∘ start z))
    (hstart : ∀ z, ∫ x, test R h a (start z x) ∂μ z ≤ M * (c + σ z))
    (hend : Test G (live.indicator (test R h a ∘ finish)))
    (hcomp : ∀ f, Test G f →
        (∫ y, f y ∂μ') ≤ ∫ z, ∫ x, (P z).pull f x ∂μ z ∂B) :
    (∫ y, live.indicator (test R h a ∘ finish) y ∂μ') ≤
      (price o a d + ε / a^(2*h)) * M * (L + c*Q) * (c + σ') := by
  let K := price o a d + ε / a^(2*h)
  have ha₁ : a ∈ Set.Icc (0:ℝ) 1 := ⟨ha.le,ha'⟩
  have hK : 0 ≤ K := add_nonneg (price_mem o ha₁ d).1 (by positivity)
  let f := live.indicator (test R h a ∘ finish)
  have hn (z : A) (x : X) : 0 ≤ (P z).pull f x :=
    integral_nonneg (fun _ => mul_nonneg ((P z).nonneg _) (hend.nonneg _))
  have hs (z : A) : Integrable (test R h a ∘ start z) (μ z) := by
    refine (integrable_const (1 : ℝ)).mono' (ht z).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    have hx := test_mem R ha₁ h (start z x)
    rw [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg ((pow_nonneg ha.le _).trans hx.1)]
    exact hx.2
  have hu (z : A) : (∫ x, (P z).pull f x ∂μ z) ≤ K * M * (c + σ z) := by
    rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hstart z) hK)
    rw [← integral_const_mul]
    exact integral_mono_of_nonneg (ae_of_all _ (hn z)) ((hs z).const_mul K)
      (ae_of_all _ (pull R E o hm ha ha' hε (hg z) hend (fun _ => le_rfl)))
  refine (hcomp _ hend).trans ?_
  rw [mul_assoc (K*M)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (shift hL hQ hc hi hB hσ) (mul_nonneg hK hM))
  rw [← integral_const_mul]
  exact integral_mono_of_nonneg (ae_of_all _ (fun z => integral_nonneg (hn z)))
    (((integrable_const c).add hi).const_mul (K*M)) (ae_of_all _ hu)

end Exterior


section Locations

variable [Fintype D]

/-- A common test base and exterior shift give a linear bound in the
base when the rare failure probability is at most its power 2h+1. -/
theorem sum_price {a ε L Q t : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hε : 0 ≤ ε)
    (he : ε ≤ a^(2*h+1)) (hL : L ≤ 1+a) (hQ : 0 ≤ Q) (ht : t ≤ a) :
    (∑ d : D, ((price o a d + ε / a^(2*h)) * (L + a*Q) + t)) ≤
      1 + a * ((1+Q) + (Fintype.card D : ℝ) * (5+2*Q)) := by
  let n := (Fintype.card D : ℝ)
  have hn : 0 ≤ n := by unfold n; positivity
  have he' : ε / a^(2*h) ≤ a := by
    rw [div_le_iff₀ (by positivity),← pow_succ']
    exact he
  have hh (d : D) : (price o a d + ε / a^(2*h)) * (L+a*Q) + t ≤
      ((if d = o then 1 else 0) + 2*a) * ((1+a)+a*Q) + a := by
    refine add_le_add (le_trans (mul_le_mul_of_nonneg_left (add_le_add_left hL (a*Q))
        (add_nonneg (price_mem o ⟨ha.le,ha'⟩ d).1 (show 0 ≤ ε / a^(2*h) by positivity)))
        (mul_le_mul_of_nonneg_right ?_ (by positivity))) ht
    unfold price
    split <;> linarith
  refine (sum_le_sum (s := univ) fun d _ => hh d).trans ?_
  rw [sum_add_distrib,← sum_mul,sum_add_distrib]
  simp only [sum_ite_eq', mem_univ, ite_true, sum_const, card_univ,nsmul_eq_mul]
  change (1 + n*(2*a))*(1+a+a*Q)+n*a ≤ 1+a*((1+Q)+n*(5+2*Q))
  nlinarith only [mul_nonneg (mul_nonneg hn (mul_nonneg ha.le (sub_nonneg.mpr ha')))
    (show 0 ≤ 1+Q by positivity)]

/-- Sum all label masses at a fixed parent before using the common
input budget. The term t allows a held terminal interior. -/
theorem parents {I : Type*} (T : D → Finset I) (M N : D → I → ℝ)
    {a ε L Q t H r q : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hε : 0 ≤ ε)
    (he : ε ≤ a^(2*h+1)) (hL : L ∈ Set.Icc (1:ℝ) (1+a)) (hQ : 0 ≤ Q)
    (ht : t ∈ Set.Icc (0:ℝ) a) (hH : 0 ≤ H) (hr : 0 ≤ r)
    (hq : r * (1 + a * ((1+Q) + (Fintype.card D : ℝ) * (5+2*Q))) ≤ q)
    (hM : ∀ d, ∑ i ∈ T d, M d i ≤ H)
    (hN : ∀ d, ∀ i ∈ T d, N d i ≤
      r * ((price o a d + ε / a^(2*h)) * (L + a*Q) + t) * M d i) :
    ∑ d, ∑ i ∈ T d, N d i ≤ q * H := by
  let c (d : D) := (price o a d + ε / a^(2*h)) * (L + a*Q) + t
  have hL₀ : 0 ≤ L := zero_le_one.trans hL.1
  have ht₀ := ht.1
  have hh (d : D) : ∑ i ∈ T d, N d i ≤ r * c d * H := by
    have := (price_mem o ⟨ha.le,ha'⟩ d).1
    have hc : 0 ≤ r * c d := by unfold c; positivity
    refine le_trans (sum_le_sum (hN d)) ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hM d) hc
  refine (sum_le_sum (s := univ) fun d _ => hh d).trans ?_
  rw [← sum_mul,← mul_sum]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (sum_price o ha ha' hε he hL.2 hQ ht.2) hr).trans hq) hH

end Locations

end Mettapedia.ProbabilityTheory.BoundaryLifetime
