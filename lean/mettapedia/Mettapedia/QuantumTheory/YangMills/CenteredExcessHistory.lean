import Mettapedia.QuantumTheory.YangMills.CenteredExcess

/-!
# Excess curvature on an actual finite sequence of centered blocks

Use the same small chord bound for the input faces and the realized
noise on the inverse patches. Derive regularity of all intervening
fields. A threshold of order the square of the *total* side suffices.
The coefficient of the incoming excess is at most twice the linear
coefficient over the full history. The coefficient on the largest
noise norm is independent of depth. The starting cutoff for these
bounds depends on the number of steps.
-/

set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.CenteredTileBound.Excess

open CenteredConnectors CenteredWords SU2CenteredBlock
open SU2WilsonBlockPilot (SU2)
open Mettapedia.Combinatorics.PolymerGas.CoverBox (box)

structure Layer where
  n : Axis → ℕ
  positive : ∀ i, NeZero (n i)
  U : Field (Box n) SU2
  sites : Finset (Box n)

def Layer.small (x : Layer) (d : ℝ) :=
  ∀ y ∈ x.sites, ∀ i j, front x.U y i j ≤ d

def Layer.controls (x : Layer) (p t A : ℝ) :=
  ∀ i j, size p x.sites (fun y => excess t (front x.U y i j)) ≤ A

theorem Layer.controls.weaken {x : Layer} {p t t' A A' : ℝ}
    (h : x.controls p t A) (hp : 0 < p) (ht : t ≤ t') (ha : A ≤ A') :
    x.controls p t' A' := by
  intro i j
  refine le_trans ?_ ((h i j).trans ha)
  exact mono hp (fun _ => le_max_right _ _) fun _ _ =>
    max_le_max (sub_le_sub_left ht _) le_rfl

/-- All input and output fields are literal link configurations. Each
hypothesis about the noise is evaluated at the actual path mean. -/
inductive Move (k : ℕ) (p d w N : ℝ) : Layer → Layer → Prop where
  | apply {n : Axis → ℕ} (hn : ∀ i, NeZero (n i)) (hn' : ∀ i, NeZero (dilate k n i))
      (U : Field (Box (dilate k n)) SU2) (V : Field (Box n) SU2)
      (P : Finset (Box (dilate k n))) (H : Finset (Box n))
      (inverse : ∀ x ∈ H, box (patchRadius k) (anchor k n x) ⊆ P)
      (peak : ∀ x ∈ rim H, ∀ a, noise (rectangle k n) U V x a ≤ d)
      (mass : ∀ a, size p (rim H) (above k n U V w a) ≤ N) :
      Move k p d w N ⟨_,hn',U,P⟩ ⟨_,hn,V,H⟩

variable {k m : ℕ} {p d t w N δ A : ℝ} {x y : Layer}

theorem Move.peak (h : Move k p d w N x y) (hs : x.small t)
    (ht : 0 ≤ t) (hd : t ≤ δ) : y.small (level k δ t d) := by
  cases h with
  | apply _ _ U V _ _ hi hn _ => exact hard U V hi ht hd hs hn

theorem Move.propagate (h : Move k p d w N x y) (hp : 1 ≤ p)
    (hs : x.small δ) (hd : 0 ≤ δ) (hu : x.controls p t A) (ht : 0 ≤ t) (ha : 0 ≤ A) :
    y.controls p (level k δ t w) (loss k p δ*A + 4*N) := by
  cases h with
  | apply hn hn' U V _ _ hi _ he =>
    let := hn
    let := hn'
    exact step U V hp hi ht hd hs ha hu he

def rate (k : ℕ) (δ : ℝ) := (2*(k:ℝ)+1)^2 + err k 1 * δ
def q (k : ℕ) (p : ℝ) := (1+factor k p)/2
def charge (k : ℕ) (p N : ℝ) := 4*N / (1 - q k p)

theorem base_rate (hk : 1 ≤ k) (hd : 0 ≤ δ) : 9 ≤ rate k δ := by
  have ha : (1:ℝ) ≤ k := by exact_mod_cast hk
  unfold rate
  have he : 0 ≤ err k 1 := by unfold err; positivity
  nlinarith [mul_nonneg he hd]

theorem grow (hk : 1 ≤ k) (hd : 0 ≤ δ) (hw : 0 ≤ w) :
    level k δ t w + w ≤ rate k δ * (t+w) := by
  have := mul_le_mul_of_nonneg_right (base_rate hk hd) hw
  change rate k δ * t + 4*w + w ≤ _
  linarith

def schedule (k : ℕ) (δ t w : ℝ) : ℕ → ℝ
  | 0 => t
  | j+1 => level k δ (schedule k δ t w j) w

theorem scheduled (hk : 1 ≤ k) (hd : 0 ≤ δ) (ht : 0 ≤ t) (hw : 0 ≤ w) (j : ℕ) :
    0 ≤ schedule k δ t w j ∧ schedule k δ t w j + w ≤ rate k δ ^ j * (t+w) := by
  induction j with
  | zero => simp [schedule,ht]
  | succ j ih =>
    rw [schedule,pow_succ',mul_assoc]
    exact ⟨level_nonneg hd ih.1 hw,(grow hk hd hw).trans (mul_le_mul_of_nonneg_left ih.2
      (by linarith [base_rate hk hd]))⟩

theorem slack (j : ℕ) (hj : j ≤ m) :
    (1+1/(2*((m:ℝ)+1)))^j ≤ 1 + j/((m:ℝ)+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hl : (j:ℝ) ≤ m := by exact_mod_cast Nat.le_of_succ_le hj
    rw [pow_succ,Nat.cast_succ]
    refine (mul_le_mul_of_nonneg_right (ih (by omega)) (by positivity)).trans ?_
    field_simp
    linarith

theorem comparisons {x y : ℝ} (hy : 0 ≤ y) (hx : 0 ≤ x)
    (h : x ≤ y * (1+1/(2*((m:ℝ)+1)))) (j : ℕ) (hj : j ≤ m) :
    x^j ≤ 2*y^j := by
  have hl : (j:ℝ) ≤ m := by exact_mod_cast hj
  refine (pow_le_pow_left₀ hx h j).trans ?_
  rw [mul_pow,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine (slack _ hj).trans ?_
  linarith [(div_le_one (by positivity : 0 < (m:ℝ)+1)).mpr (by linarith : (j:ℝ) ≤ m+1)]

def cut (k m : ℕ) (p : ℝ) :=
  min (cutoff k p) (factor k p/(2*((m:ℝ)+1)*(1+err k 1*(1+multiplicity k p))))

def start (k m : ℕ) (p : ℝ) := cut k m p / (4*((2*(k:ℝ)+1)^2)^m)

theorem cut_pos (hk : 1 ≤ k) (hp : 0 < p) (hp' : p < 2) (m : ℕ) : 0 < cut k m p := by
  refine lt_min (cutoff_pos hk hp hp') ?_
  unfold factor err multiplicity
  positivity

theorem start_pos (hk : 1 ≤ k) (hp : 0 < p) (hp' : p < 2) (m : ℕ) : 0 < start k m p :=
  div_pos (cut_pos hk hp hp' m) (by positivity)

theorem cut_bounds (hk : 1 ≤ k) (hp : 0 < p) (hp' : p < 2)
    (j : ℕ) (hj : j ≤ m) :
    rate k (cut k m p)^j ≤ 2*((2*(k:ℝ)+1)^2)^j ∧
    loss k p (cut k m p)^j ≤ 2*(factor k p)^j := by
  have he : 0 ≤ err k 1 := by unfold err; positivity
  have hf : 0 ≤ factor k p := by unfold factor; positivity
  have hh : 0 ≤ multiplicity k p := by unfold multiplicity; positivity
  have hc := cut_pos hk hp hp' m
  have hl := (le_div_iff₀ (by positivity :
      0 < 2*((m:ℝ)+1)*(1+err k 1*(1+multiplicity k p)))).mp
    (show cut k m p ≤ _ from min_le_right _ _)
  have ha : cut k m p * (1+err k 1*(1+multiplicity k p)) ≤ factor k p/(2*((m:ℝ)+1)) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hu := mul_nonneg (mul_nonneg he hc.le) hh
  have hb : (1:ℝ) ≤ k := by exact_mod_cast hk
  constructor
  · apply comparisons (by positivity) (show 0 ≤ rate k (cut k m p) by
      unfold rate; positivity) _ j hj
    have hu' := div_le_div_of_nonneg_right
      ((factor_lt hk hp hp').le.trans (show 1 ≤ (2*(k:ℝ)+1)^2 by nlinarith))
        (by positivity : 0 ≤ 2*((m:ℝ)+1))
    unfold rate
    rw [mul_add,mul_one,← mul_div_assoc,mul_one]
    linarith
  · apply comparisons hf (show 0 ≤ loss k p (cut k m p) by unfold loss; positivity) _ j hj
    unfold loss
    rw [mul_add,mul_one,← mul_div_assoc,mul_one]
    linarith [mul_nonneg he hc.le]

variable {X : ℕ → Layer}

theorem regular (hk : 1 ≤ k) (hp : 0 < p) (hp' : p < 2)
    (hm : ∀ i < m, Move k p (start k m p) w N (X i) (X (i+1)))
    (hs : (X 0).small (start k m p)) (j : ℕ) (hj : j ≤ m) :
    (X j).small (cut k m p) := by
  have hd := (cut_pos hk hp hp' m).le
  have hd' := (start_pos hk hp hp' m).le
  let T := schedule k (cut k m p) (start k m p) (start k m p)
  have h (i : ℕ) (hi : i ≤ m) : 0 ≤ T i ∧ T i ≤ cut k m p := by
    obtain ⟨hl,hu⟩ := scheduled hk hd hd' hd' i
    refine ⟨hl,le_trans (le_add_of_nonneg_right hd') (hu.trans ?_)⟩
    have hb : (1:ℝ) ≤ (2*(k:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hr := (cut_bounds hk hp hp' i hi).1.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb hi) (by norm_num))
    refine (mul_le_mul_of_nonneg_right hr (add_nonneg hd' hd')).trans_eq ?_
    unfold start
    field_simp
    ring
  have hu : (X j).small (T j) := by
    induction j with
    | zero => exact hs
    | succ i ih =>
      have hi := Nat.le_of_succ_le hj
      exact (hm i hj).peak (ih hi) (h i hi).1 (h i hi).2
  exact fun _ hy _ _ => (hu _ hy _ _).trans (h j hj).2

/-- Iteration on a sequence of regular patches. Only the *incoming*
sites of each step need obey the bound. The noise budget N bounds
each step and direction separately. -/
theorem iterate (hk : 1 ≤ k) (hp : 1 ≤ p) (hp' : p < 2)
    (ht : 0 ≤ t) (hw : 0 ≤ w) (ha : 0 ≤ A) (hn : 0 ≤ N)
    (hd : 0 ≤ δ) (hd' : δ ≤ cutoff k p)
    (hm : ∀ i < m, Move k p d w N (X i) (X (i+1)))
    (hs : ∀ i < m, (X i).small δ)
    (hf : (X 0).controls p t A) :
    (X m).controls p (schedule k δ t w m) (loss k p δ^m*A + charge k p N) := by
  have hp0 := zero_lt_one.trans_le hp
  obtain ⟨hl,hq⟩ := contraction hk hp0 hp' hd'
  have hl' : 0 ≤ loss k p δ := by unfold loss factor multiplicity err; positivity
  have hc : 0 ≤ charge k p N := div_nonneg (by positivity) (sub_nonneg.mpr hq.le)
  have he : loss k p δ * charge k p N + 4*N ≤ charge k p N := by
    have hu : (1 - (1+factor k p)/2) * charge k p N = 4*N := by
      unfold charge q
      rw [mul_div_cancel₀ _ (sub_pos.mpr hq).ne']
    linarith [mul_le_mul_of_nonneg_right hl hc]
  induction m with
  | zero =>
    rw [schedule,pow_zero,one_mul]
    exact hf.weaken hp0 le_rfl (le_add_of_nonneg_right hc)
  | succ m ih =>
    have hh := ih (fun i hi => hm i (by omega)) (fun i hi => hs i (by omega))
    rw [schedule,pow_succ']
    refine ((hm m (by omega)).propagate hp (hs m (by omega)) hd hh
      (scheduled hk hd ht hw m).1 (by positivity)).weaken hp0 le_rfl ?_
    linarith

/-- An entire group with only the initial field and the noises cut.
All intermediate curvature bounds are conclusions. -/
theorem group_bound (hk : 1 ≤ k) (hp : 1 ≤ p) (hp' : p < 2)
    (ht : 0 ≤ t) (hw : 0 ≤ w) (ha : 0 ≤ A) (hn : 0 ≤ N)
    (hm : ∀ i < m, Move k p (start k m p) w N (X i) (X (i+1)))
    (hs : (X 0).small (start k m p)) (hf : (X 0).controls p t A) :
    (X m).controls p (2*((2*(k:ℝ)+1)^2)^m*(t+w))
      (2*factor k p^m*A + charge k p N) := by
  have hp0 := zero_lt_one.trans_le hp
  have hd := (cut_pos hk hp0 hp' m).le
  have hh := iterate hk hp hp' ht hw ha hn hd (min_le_left _ _) hm
    (fun i hi => regular hk hp0 hp' hm hs i hi.le) hf
  obtain ⟨hr,hl⟩ := cut_bounds hk hp0 hp' m le_rfl
  exact hh.weaken hp0 ((le_add_of_nonneg_right hw).trans ((scheduled hk hd ht hw m).2.trans
    (mul_le_mul_of_nonneg_right hr (add_nonneg ht hw))))
    (add_le_add (mul_le_mul_of_nonneg_right hl ha) le_rfl)

/-- The version charging the full chord on the upper tail. -/
theorem tail (hk : 1 ≤ k) (hp : 1 ≤ p) (hp' : p < 2)
    (ht : 0 ≤ t) (hw : 0 ≤ w) (ha : 0 ≤ A) (hn : 0 ≤ N)
    (hm : ∀ i < m, Move k p (start k m p) w N (X i) (X (i+1)))
    (hs : (X 0).small (start k m p)) (hf : (X 0).controls p t A) (i j : Axis) :
    size p ((X m).sites.filter fun x =>
        4*((2*(k:ℝ)+1)^2)^m*(t+w) < front (X m).U x i j)
      (fun x => front (X m).U x i j) ≤ 4*factor k p^m*A + 2*charge k p N := by
  let T := 2*((2*(k:ℝ)+1)^2)^m*(t+w)
  let f := fun x => excess T (front (X m).U x i j)
  have he (x) : 0 ≤ f x := le_max_right _ _
  have hp0 := zero_lt_one.trans_le hp
  have hh (x) (hx : 4*((2*(k:ℝ)+1)^2)^m*(t+w) < front (X m).U x i j) :
      front (X m).U x i j ≤ 2*f x := by
    unfold f excess T
    linarith [le_max_left (front (X m).U x i j - 2*((2*(k:ℝ)+1)^2)^m*(t+w)) 0]
  refine (mono hp0 (fun x => front_nn _ x _ _)
    (fun x hx => hh x (mem_filter.mp hx).2)).trans ?_
  rw [mul hp0 _ he (by norm_num : (0:ℝ) ≤ 2)]
  have hu := group_bound hk hp hp' ht hw ha hn hm hs hf i j
  refine (mul_le_mul_of_nonneg_left ((restrict hp0 he (filter_subset _ _)).trans hu)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  ring

end Mettapedia.QuantumTheory.YangMills.CenteredTileBound.Excess
