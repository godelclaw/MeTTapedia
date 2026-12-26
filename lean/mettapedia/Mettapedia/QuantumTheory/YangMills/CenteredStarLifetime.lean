import Mettapedia.QuantumTheory.YangMills.CenteredWilsonRegion
import Mettapedia.QuantumTheory.YangMills.CenteredStarPerturbation

/-!
# Sharp time scale for paths starting near a centered antipodal star

Every pattern has mean radius equal to the inverse cube of the side.
The off-star error grows more slowly. An explicit quadratic margin
in the radius pays the full nonlinear polar correction while the
allowed noise increases geometrically with time.
-/

set_option autoImplicit false
noncomputable section

open Finset Real MeasureTheory
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.StarPaths

open CenteredConnectors Exterior CenteredTileBound
open Mettapedia.ProbabilityTheory.BoundaryPropagation

variable {x y u v t : ℝ} {k : ℕ}

theorem expansion (hk : 1 ≤ k) : 12*span k ≤ 5*amp k := by
  have hh : (1:ℝ) ≤ k := by exact_mod_cast hk
  unfold span amp
  nlinarith [mul_nonneg (sq_nonneg ((k:ℝ)-1)) (Nat.cast_nonneg (α := ℝ) k),
    sq_nonneg ((k:ℝ)-1)]

theorem growth (hk : 1 ≤ k) : 27 ≤ amp k := by
  have hh : (1:ℝ) ≤ k := by exact_mod_cast hk
  rw [show (27:ℝ) = 3^3 by norm_num]
  exact pow_le_pow_left₀ (by norm_num) (by linarith : 3 ≤ 2*(k:ℝ)+1) 3

def radius (x y : ℝ) := 3*x-2*y+32*x^2

lemma radius_upper (hy : 0 ≤ y) (hx : x ≤ 1/32) (hx' : 0 ≤ x) : radius x y ≤ 4*x := by
  unfold radius
  nlinarith

lemma radius_lower (h : y ≤ x) : x ≤ radius x y := by unfold radius; nlinarith

/-- The factor on the star error is the exact linear amplification.
The other links carry an extra factor six times the path length. -/
theorem amplification (hk : 1 ≤ k) (hu : 0 ≤ u) (hv : 0 ≤ v) (ht : 0 ≤ t)
    (hw : v + 6*span k*u ≤ x) (hx : amp k*x < 1) :
    span k*u+v < (amp k)⁻¹ ∧
    (span k*u+v+t)/((amp k)⁻¹-(span k*u+v)) + 6*span k*(2*span k*u+t) ≤
      amp k*(x+4*t)/(1-amp k*x) := by
  let d := span k
  let r := amp k
  have hd : 0 < d := span_pos k
  have hr : 0 < r := amp_pos k
  have hh : 12*d ≤ 5*r := expansion hk
  have ha : d*u+v ≤ x := by linarith only [hw, mul_nonneg hd.le hu]
  have hb : x < r⁻¹ := by rw [← one_div,lt_div_iff₀ hr,mul_comm]; exact hx
  refine ⟨ha.trans_lt hb,?_⟩
  have hz : 0 ≤ x := le_trans (by positivity) ha
  have h₁ : 0 < r⁻¹-x := sub_pos.mpr hb
  have h₂ : 0 < 1-r*x := sub_pos.mpr hx
  change (d*u+v+t)/(r⁻¹-(d*u+v)) + 6*d*(2*d*u+t) ≤ r*(x+4*t)/(1-r*x)
  calc
    _ ≤ (d*u+v+t)/(r⁻¹-x) + 6*d*(2*d*u+t) := by
      gcongr
    _ = r*(d*u+v+t)/(1-r*x) + 6*d*(2*d*u+t) := by
      congr 1
      field_simp
    _ ≤ _ := by
      rw [← le_sub_iff_add_le', ← sub_div,le_div_iff₀ h₂]
      refine (mul_le_of_le_one_right (by positivity)
        (sub_le_self 1 (mul_nonneg hr.le hz))).trans ?_
      linarith only [mul_le_mul_of_nonneg_right hh (mul_nonneg hd.le hu),
        mul_le_mul_of_nonneg_right hh ht, mul_nonneg hr.le ht,
        mul_le_mul_of_nonneg_left hw hr.le]

theorem grow_radius {r : ℝ} (hr : 4 ≤ r) (hy : 0 ≤ y) (hyx : y ≤ x)
    (hx : r*x ≤ 1/32) :
    r*radius x y < 1 ∧
      r*(radius x y+4*(y/4))/(1-r*radius x y) ≤ radius (r*x) (r*y/2) := by
  have hx' := hy.trans hyx
  have hr' : 0 < r := by linarith
  have h₁ := radius_upper hy ((le_mul_of_one_le_left hx' (by linarith : 1 ≤ r)).trans hx) hx'
  have h₂ := radius_upper (y := r*y/2) (by positivity) hx (by positivity)
  have he : r*radius x y ≤ 4*(r*x) := by
    linarith only [mul_le_mul_of_nonneg_left h₁ hr'.le]
  have hs : r*radius x y < 1 := by linarith only [he,hx]
  refine ⟨hs,?_⟩
  rw [div_le_iff₀ (by linarith)]
  have he' : radius (r*x) (r*y/2) * (r*radius x y) ≤ 4*(r*x) * (4*(r*x)) :=
    mul_le_mul h₂ he (mul_nonneg hr'.le (hx'.trans (radius_lower hyx))) (by positivity)
  have hc : 4*(r*x) * (4*(r*x)) ≤ 32*r*(r-1)*x^2 := by
    have := mul_nonneg (mul_nonneg hr'.le (by linarith : 0 ≤ r-2)) (sq_nonneg x)
    linarith
  have ha : radius (r*x) (r*y/2) - r*(radius x y+4*(y/4)) = 32*r*(r-1)*x^2 := by
    unfold radius
    ring
  linarith only [he',hc,ha]

variable {n : Axis → ℕ} [∀ i, NeZero (n i)]

variable {b : Pattern} {δ : ℝ}

/-- Tolerance test for all six distinct pair readings in both orders. -/
def matchesPattern (b : Pattern) (δ : ℝ) (U : Config n) : Prop :=
  ∀ i j : Axis, i ≠ j → |front U (-unit n j) i j - reading b i j| ≤ δ

def tube (b : Pattern) (k : ℕ) (x y : ℝ) : Set (Config n) :=
  {X | ∃ u v, Near b X u v ∧ v + 6*span k*u ≤ radius x y}

omit [∀ i, NeZero (n i)] in
theorem visible (hn : ∀ i, 2 ≤ n i) (hy : 0 ≤ y) (hyx : y ≤ x) (hx : x ≤ 1/32)
    (hd : 16*x ≤ δ) {X : Config n} (h : X ∈ tube b k x y) :
    matchesPattern b δ X := by
  obtain ⟨u,v,hh,hw⟩ := h
  intro i j hij
  exact (hh.visible hn (hw.trans (radius_upper hy hx (hy.trans hyx))) hij).trans (by linarith)

theorem propagate (b : Pattern) (hn : ∀ i, 2 ≤ n i) (hk : 1 ≤ k)
    (hy : 0 ≤ y) (hyx : y ≤ x) (hx : amp k*x ≤ 1/32) {P : Set (Box n)} (hp : 0 ∈ P)
    {β : ℝ} (hb : 0 ≤ β) :
    (draw k (fun _ => 4*β) P 1).Preserves (tube b k x y)
      (tube b k (amp k*x) (amp k*y/2)) (1 - toll (4*β) (y/4) * ((kept P)ᶜ : Finset _).card) := by
  refine draw_preserves (by positivity) (y/4)
    (fun l hl => by simpa using hl) _ ?_
  rintro U ⟨u,v,h,hw⟩ X ho hs
  obtain ⟨ha,hb'⟩ := grow_radius (by linarith [growth hk] : 4 ≤ amp k) hy hyx hx
  obtain ⟨hl,hm⟩ := amplification hk h.outer h.inner (by positivity : 0 ≤ y/4) hw ha
  exact ⟨_,_,update hn h hp ho (by positivity : 0 ≤ y/4) hs hl, hm.trans hb'⟩

def levels (k : ℕ) (n : Axis → ℕ) : ℕ → Axis → ℕ
  | 0 => n
  | j+1 => dilate k (levels k n j)

instance levels_ne (k : ℕ) (n : Axis → ℕ) [∀ i, NeZero (n i)] (j : ℕ) (i : Axis) :
    NeZero (levels k n j i) := by
  induction j with
  | zero => exact (inferInstance : NeZero (n i))
  | succ j ih =>
    rw [levels]
    exact ⟨Nat.mul_ne_zero (by omega) ih.out⟩

omit [∀ i, NeZero (n i)] in
theorem levels_ge (hn : ∀ i, 2 ≤ n i) (k j : ℕ) (i : Axis) :
    2 ≤ levels k n j i := by
  induction j with
  | zero => exact hn i
  | succ j ih =>
    rw [levels]
    exact ih.trans (Nat.le_mul_of_pos_left _ (by omega))

omit [∀ i, NeZero (n i)] in
theorem match_gauge (g : Box n → SU2WilsonBlockPilot.SU2) (U : Config n) :
    matchesPattern b δ (CenteredWords.gauge (unit n) g U) ↔ matchesPattern b δ U := by
  have hc (x : Box n) (i j : Axis) :
      front (CenteredWords.gauge (unit n) g U) x i j = front U x i j := by
    unfold front curve
    rw [face_gauge, ← CenteredTileBound.right _ 1 (g x),inv_mul_cancel_right,
      one_mul,← CenteredTileBound.left (g x) _ 1, mul_one]
  simp only [matchesPattern,hc]

theorem measurable_match (b : Pattern) (δ : ℝ) :
    MeasurableSet {U : Config n | matchesPattern b δ U} := by
  simp only [matchesPattern,Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => measurableSet_le (by fun_prop) measurable_const

def observe (b : Pattern) (δ : ℝ) (f : Config n → ℝ) (U : Config n) : ℝ :=
  if matchesPattern b δ U then f U else 1

theorem observe_test {P : Set (Box n)} {f : Config n → ℝ} (h : Test (orbit P) f) :
    Test (orbit P) (observe b δ f) := by
  refine ⟨Measurable.ite (measurable_match b δ) h.measurable measurable_const,?_,?_,?_⟩
  · intro U; unfold observe; split; exact h.nonneg _; exact zero_le_one
  · intro U; unfold observe; split; exact h.le _; exact le_rfl
  intro U V he
  unfold observe
  rw [h.invariant _ _ he]
  obtain ⟨g,_,rfl⟩ := he
  simp only [match_gauge]

variable (k R : ℕ) (β : ℝ) (b δ)

/-- Test every layer including the initial and final fields. The
complement is a lower bound for survival when testing less often. -/
def failure (n : Axis → ℕ) [∀ i, NeZero (n i)] :
    (j : ℕ) → Config (levels k n j) → ℝ
  | 0 => observe b δ (fun _ => 0)
  | j+1 => observe b δ ((draw k (fun _ => 4*β) (region R (0 : Box (levels k n j))) 1).pull
    (failure n j))

theorem failure_test (j : ℕ) :
    Test (orbit (region R 0)) (failure b δ k R β n j) := by
  induction j with
  | zero => exact observe_test ⟨measurable_const,fun _ => le_rfl,fun _ => zero_le_one,
      fun _ _ _ => rfl⟩
  | succ j ih =>
    rw [failure]
    apply observe_test
    refine Draw.pull_test _ (draw_respects ?_ _ _) ih
    have hh := region_map (n := levels k n j) k R 0
    have hz : parent k (levels k n j) 0 = 0 := by
      simpa only [anchor_zero] using Cube.parent_anchor k (0 : Box (levels k n j))
    rwa [hz] at hh

variable {k β}

lemma loss_half (hk : 1 ≤ k) (hy : 1 ≤ β*(y/4)^2) :
    2 * loss R (4*β) (amp k*y/2/4) ≤ loss R (4*β) (y/4) := by
  let a := 3/2*log 2 - 4*β/4*(amp k*y/2/4)^2
  let b := 3/2*log 2 - 4*β/4*(y/4)^2
  have he : a+1 ≤ b := by
    have hc : 2 ≤ (amp k/2)^2 := by nlinarith [growth hk]
    unfold a b
    linarith only [hy,mul_le_mul_of_nonneg_right hc (zero_le_one.trans hy)]
  have hh : 2 * Real.exp a ≤ Real.exp b :=
    calc
      _ ≤ Real.exp 1 * Real.exp a := mul_le_mul_of_nonneg_right
        (by linarith [add_one_le_exp (1:ℝ)]) (exp_pos _).le
      _ ≤ _ := by rw [← exp_add,add_comm]; exact exp_le_exp.mpr he
  change 2 * ((size R:ℝ)*Real.exp a) ≤ (size R:ℝ)*Real.exp b
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hh (by positivity)

omit [∀ i, NeZero (n i)] in
lemma noise_ge (hk : 1 ≤ k) (hy : 1 ≤ β*(y/4)^2) :
    1 ≤ β*(amp k*y/2/4)^2 := by
  have hc : 1 ≤ (amp k/2)^2 := by nlinarith [growth hk]
  linarith only [hy,mul_le_mul_of_nonneg_right hc (zero_le_one.trans hy)]

theorem failure_bound (hn : ∀ i, 2 ≤ n i) (hk : 1 ≤ k) (hb : 0 ≤ β) (j : ℕ)
    (hy : 0 ≤ y) (hyx : y ≤ x) (hb' : 1 ≤ β*(y/4)^2) (hx : amp k^j*x ≤ 1/32)
    (hd : 16*(amp k^j*x) ≤ δ)
    {U : Config (levels k n j)} (hu : U ∈ tube b k x y) :
    failure b δ k R β n j U ≤ 2 * loss R (4*β) (y/4) := by
  have hr : 1 ≤ amp k := by linarith [growth hk]
  have hx' : 0 ≤ x := hy.trans hyx
  induction j generalizing x y with
  | zero =>
    have hv := visible (levels_ge hn k 0) hy hyx (by simpa using hx) (by simpa using hd) hu
    rw [failure,observe,ite_eq_left hv]
    unfold loss toll
    positivity
  | succ j ih =>
    have hw : amp k*x ≤ 1/32 := by
      rw [pow_succ, mul_assoc] at hx
      exact (le_mul_of_one_le_left (mul_nonneg (amp_pos k).le hx') (one_le_pow₀ hr)).trans hx
    have hv := visible (levels_ge hn k (j+1)) hy hyx
      ((le_mul_of_one_le_left hx' hr).trans hw)
      ((mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hx' (one_le_pow₀ (n := j+1) hr))
        (by norm_num : (0:ℝ) ≤ 16)).trans hd) hu
    have hz : (0 : Box (levels k n j)) ∈ region R 0 :=
      Mettapedia.Combinatorics.PolymerGas.CoverBox.center R _
    have hp := propagate b (levels_ge hn k j) hk hy hyx hw hz hb
    let m := loss R (4*β) (y/4)
    have hm : 0 ≤ m := by unfold m loss toll; positivity
    rcases le_total 1 m with h₁ | h₁
    · exact ((failure_test b δ k R β (n := n) (j+1)).le U).trans (by change 1 ≤ 2*m; linarith)
    have ha : 0 ≤ amp k*y/2 := div_nonneg (mul_nonneg (amp_pos k).le hy) (by norm_num)
    have hc : amp k*y/2 ≤ amp k*x := by
      linarith only [ha,mul_le_mul_of_nonneg_left hyx (amp_pos k).le]
    have hi (V : Config (levels k n j)) (hV : V ∈ tube b k (amp k*x) (amp k*y/2)) :
        failure b δ k R β n j V ≤ 1 - (1-m) := by
      rw [sub_sub_cancel]
      have h' : amp k^j*(amp k*x) ≤ 1/32 := by rwa [pow_succ, mul_assoc] at hx
      exact (ih ha hc (noise_ge hk hb') h' (by rwa [pow_succ, mul_assoc (amp k^j)] at hd) hV (ha.trans hc)).trans (loss_half R hk hb')
    have hh := Draw.pull_le _ hp (failure_test b δ k R β j) (sub_nonneg.mpr h₁) hi hu
    rw [failure]
    unfold observe
    rw [ite_eq_left hv]
    refine hh.trans ?_
    have he : toll (4*β) (y/4) * (#(internal R (0 : Box (levels k n j))):ℝ) ≤ m := by
      unfold m loss
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast internal_size R _)
        (by unfold toll; positivity)
    have he' := mul_le_mul_of_nonneg_right (sub_le_sub_left he 1) (sub_nonneg.mpr h₁)
    change 1-(1-toll (4*β) (y/4) * (#(internal R (0 : Box (levels k n j))):ℝ)) * (1-m) ≤ 2*m
    linarith only [he',sq_nonneg m]

/-- A deterministic star gives a uniform lower bound on survival
through all j layers. The first draw already has a positive density. -/
theorem from_model (hn : ∀ i, 2 ≤ n i) (hk : 1 ≤ k) (hb : 0 ≤ β) (j : ℕ)
    (hd : 0 < δ) (hd' : δ ≤ 1/2) (ht : 1 ≤ β*δ^2/(4096*(amp k^j)^2)) :
    failure b δ k R β n j (model b _) ≤
      2 * size R * Real.exp (3/2*log 2 - β*δ^2/(4096*(amp k^j)^2)) := by
  let e := δ/(16*amp k^j)
  have hr := amp_pos k
  have he : 0 < e := by unfold e; positivity
  have he' : β*(e/4)^2 = β*δ^2/(4096*(amp k^j)^2) := by
    unfold e
    field_simp
    ring
  have hh : Near b (model b (levels k n j)) 0 0 := by
    refine ⟨le_rfl,le_rfl,?_,?_⟩
    · intro l hl
      rw [supported (b := b) l hl]
      simp [gap]
    · intro l _
      simp [gap]
  have hu : model b (levels k n j) ∈ tube b k e e :=
    ⟨0,0,hh,by simpa using he.le.trans (radius_lower (le_refl e))⟩
  have hx : amp k^j * e = δ/16 := by unfold e; field_simp
  have hf := failure_bound b δ R hn hk hb j he.le le_rfl (ht.trans_eq he'.symm)
    (by linarith) (by linarith) hu
  unfold loss toll at hf
  rw [show 4*β/4 = β by ring,he',← mul_assoc] at hf
  exact hf

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.StarPaths
