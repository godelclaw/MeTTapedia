import Mettapedia.QuantumTheory.YangMills.CenteredMarginalAction

/-!
# Finite histories of observed actions

The inverse cell patch can be expanded before doing any integrations.
This gives a variational comparison with an error budget that grows
with the number of sites in the inverse cone, independently of the
periods of the surrounding lattice.
-/

set_option autoImplicit false
noncomputable section

open Finset MeasureTheory Real
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.HaarVolume.MarginalAction

open CenteredConnectors CenteredWords Exterior
open SU2CenteredBlock.Tree (Edge)
open SU2WilsonAveragedClassical (kernelCorrection kernelCorrection_nonneg)
open StarPaths (span)

/-- Costs on the observed inverse cone. The base is the genuine marginal
at the time where this history starts. All earlier times are retained
in that marginal. The schedule has its latest kernel at the head. -/
def trials (β : ℝ) (p : Schedule) : (n : Axis → ℕ) → [∀ i, NeZero (n i)] →
    Schedule → Finset (Edge n) → Config n → Set ℝ
  | n, _, [], D, V => {price D (evolve β n p) V}
  | n, _, (k,s)::r, D, V =>
    {a | ∃ U : Config (dilate k n), ∃ c ∈ trials β p (dilate k n) r (patch k D) U,
      a = c + s * loss D V U}

/-- The two sites defining each link are shared by all observations. -/
def budget (β r : ℝ) (p : Schedule) : Schedule → ℝ
  | [] => 0
  | (k,s)::q =>
    let b := ((2*(k:ℝ)+1)^4)
    let z := patchPrice β (q ++ p)
    4 * (kernelCorrection s + 2*s*span k*r) +
      b * (4 * (z*r^2/2 + log (96/r^3)) + budget β r p q)

variable {n : Axis → ℕ} [∀ i, NeZero (n i)] {β r s : ℝ} {p q : Schedule}

private theorem previous (hp : 0 ≤ patchPrice β p) (hq : ∀ a ∈ q, 0 ≤ a.2) :
    0 ≤ patchPrice β (q ++ p) := by
  cases q with
  | nil => exact hp
  | cons a q =>
    obtain ⟨k,s⟩ := a
    have hs : 0 ≤ s := hq (k,s) (List.mem_cons_self ..)
    change 0 ≤ 4*s
    positivity

private theorem log_price (hr : 0 < r) (hu : r ≤ 1) : 0 ≤ log (96/r^3) := by
  apply log_nonneg
  rw [le_div_iff₀ (by positivity),one_mul]
  exact (pow_le_one₀ hr.le hu).trans (by norm_num)

theorem budget_nn (hr : 0 < r) (hu : r ≤ 1)
    (hp : 0 ≤ patchPrice β p) (hq : ∀ a ∈ q, 0 ≤ a.2) :
    0 ≤ budget β r p q := by
  induction q with
  | nil => exact le_rfl
  | cons a q ih =>
    obtain ⟨k,s⟩ := a
    have hs : 0 ≤ s := hq (k,s) (List.mem_cons_self ..)
    have hq' := fun a ha => hq a (List.mem_cons_of_mem _ ha)
    have hc := kernelCorrection_nonneg hs
    have hl := log_price hr hu
    have hz := previous hp hq'
    have hm := ih hq'
    rw [budget]
    dsimp only [span]
    positivity


private theorem charge (d t e f : ℝ) (hd : d ≤ e*4) (ht : t ≤ f*4)
    {b u z v w : ℝ} (hf : f ≤ e*b)
    (hu : 0 ≤ u) (hz : 0 ≤ z) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    d*u + t*z + d*v + f*w ≤ e * (4*(u+v) + b*(4*z+w)) := by
  linarith only [mul_le_mul_of_nonneg_right hd (add_nonneg hu hv),
    mul_le_mul_of_nonneg_right ht hz, mul_le_mul_of_nonneg_right hf
      (show 0 ≤ 4*z+w by positivity)]

private theorem step_budget (hr : 0 < r) (hu : r ≤ 1) (hp : 0 ≤ patchPrice β p)
    (hq : ∀ a ∈ q, 0 ≤ a.2) (k : ℕ) (hs : 0 ≤ s) (D : Finset (Edge n)) :
    D.card * kernelCorrection s + error k s (patchPrice β (q++p)) r D.card (patch k D).card +
      (ends (patch k D)).card * budget β r p q ≤
      (ends D).card * budget β r p ((k,s)::q) := by
  have he : ((ends (patch k D)).card:ℝ) ≤ (ends D).card * (2*(k:ℝ)+1)^4 := by
    exact_mod_cast patch_ends k D
  have hc := previous hp hq
  have hl := log_price hr hu
  have ha := charge D.card (patch k D).card (ends D).card (ends (patch k D)).card
    (by exact_mod_cast links_card D) (by exact_mod_cast links_card (patch k D))
    he (kernelCorrection_nonneg hs)
    (show 0 ≤ patchPrice β (q++p)*r^2/2 + log (96/r^3) by positivity)
    (show 0 ≤ 2*s*span k*r by unfold span; positivity)
    (budget_nn hr hu hp hq)
  rw [budget]
  dsimp only [error]
  linarith only [ha]

theorem compare (hr : 0 < r) (hu : r ≤ 1) (hp : 0 ≤ patchPrice β p)
    (hq : ∀ a ∈ q, 0 ≤ a.2) (D : Finset (Edge n)) (V : Config n) :
    let a := price D (evolve β n (q ++ p)) V
    let d := (ends D).card * budget β r p q
    (∀ c ∈ trials β p n q D V, a ≤ c + d) ∧
    ∃ c ∈ trials β p n q D V, c ≤ a + d := by
  dsimp only
  induction q generalizing n with
  | nil => simp [budget,trials]
  | cons a q ih =>
    obtain ⟨k,s⟩ := a
    have hs : 0 ≤ s := hq (k,s) (List.mem_cons_self ..)
    have hq' := fun a ha => hq a (List.mem_cons_of_mem _ ha)
    have hz := previous hp hq'
    obtain ⟨m,hm,hl,_⟩ := generated β (q++p) hz k hs hr hu D V
    have hb := step_budget hr hu hp hq' k hs D
    have hc := mul_nonneg (show (0:ℝ) ≤ D.card by positivity) (kernelCorrection_nonneg hs)
    have hv := log_price hr hu
    have hj : 0 ≤ error k s (patchPrice β (q++p)) r D.card (patch k D).card := by
      unfold error span
      positivity
    rw [List.cons_append,trials]
    constructor
    · rintro a ⟨U,c,hh,rfl⟩
      have hh' := (ih hq' (patch k D) U).1 c hh
      have hm' := hm.2 (Set.mem_range_self U)
      linarith only [hl.2,hb,hc,hh',hm']
    · obtain ⟨U,hu'⟩ := hm.1
      obtain ⟨c,hh,hc'⟩ := (ih hq' (patch k D) U).2
      refine ⟨_,⟨U,c,hh,rfl⟩,?_⟩
      linarith only [hl.1,hb,hj,hc',hu']


/-- Number of input sites per terminal site for an arbitrary list of centered steps. -/
def multiplicity : Schedule → ℝ
  | [] => 1
  | (k,_)::q => (2*(k:ℝ)+1)^4 * multiplicity q

theorem multiplicity_ge (q : Schedule) : 1 ≤ multiplicity q := by
  induction q with
  | nil => exact le_rfl
  | cons a q ih =>
    obtain ⟨k,s⟩ := a
    rw [multiplicity]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by simp)) ih

variable {A : ℝ}

private theorem cap_log (ha : 1 ≤ A) : log (96/(A⁻¹)^3) ≤ 7 + 3*log (1+A) := by
  have hp : 0 < A := by linarith
  have hc : log 96 ≤ 7 := by
    refine (log_le_log (by norm_num : (0:ℝ) < 96) (by norm_num : (96:ℝ) ≤ 2^7)).trans ?_
    rw [log_pow]
    norm_num
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [log_div (by norm_num) (by positivity), log_pow,log_inv]
  push_cast
  linarith only [hc,log_le_log hp (show A ≤ 1+A by linarith)]

private theorem level_bound {z : ℝ} {k : ℕ}
    (hs : 0 ≤ s) (hs' : s ≤ A) (hz : z ≤ 24*A) (ha : 1 ≤ A) :
    4 * (kernelCorrection s + 2*s*span k*A⁻¹) +
      (2*(k:ℝ)+1)^4 * (4 * (z*(A⁻¹)^2/2 + log (96/(A⁻¹)^3))) ≤
        (2*(k:ℝ)+1)^4 * (124 + 18*log (1+A)) := by
  have hA : 0 < A := by linarith
  let m := (2*(k:ℝ)+1)^4
  have h1 : 1 ≤ 2*(k:ℝ)+1 := by linarith
  have h2 : (2*(k:ℝ)+1) ≤ m := le_self_pow₀ h1 (by decide)
  have hc : kernelCorrection s ≤ m * (2+3/2*log (1+A)) := by
    have hh := log_le_log (show 0 < 1+s by positivity) (add_le_add_right hs' 1)
    have hl := log_nonneg (show 1 ≤ 1+A by linarith)
    exact (logarithmic hs).trans ((show 2 + 3/2*log (1+s) ≤ 2 + 3/2*log (1+A)
      by linarith).trans (le_mul_of_one_le_left (by positivity) (h1.trans h2)))
  have ht : 2*s*span k*A⁻¹ ≤ 10*m := by
    rw [mul_inv_le_iff₀ hA]
    have hv : 0 ≤ span k := by unfold span; positivity
    have hb : 2*span k ≤ 10*m := by unfold span; linarith only [h2]
    linarith only [mul_le_mul_of_nonneg_right hs' hv,mul_le_mul_of_nonneg_right hb hA.le]
  have hw : z*(A⁻¹)^2/2 ≤ 12 := by
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2),inv_pow,mul_inv_le_iff₀ (by positivity)]
    nlinarith
  have hr := mul_le_mul_of_nonneg_left (add_le_add hw (cap_log ha)) (zero_le_one.trans (h1.trans h2))
  change 4 * _ + m * _ ≤ m * _
  linarith only [hr,hc,ht]


/-- The factor 8 in the one-patch bound is paid only once.
All sides are odd and at least three. -/
theorem budget_bound (ha : 1 ≤ A) (hp : patchPrice β p ≤ 24*A)
    (hq : ∀ a ∈ q, 1 ≤ a.1 ∧ a.2 ∈ Set.Icc (0:ℝ) A) :
    budget β A⁻¹ p q ≤ (multiplicity q - 1) * (128 + 20*log (1+A)) := by
  induction q with
  | nil => simp [budget,multiplicity]
  | cons a q ih =>
    obtain ⟨k,s⟩ := a
    have hk : 1 ≤ k := (hq (k,s) (List.mem_cons_self ..)).1
    have hs : s ∈ Set.Icc (0:ℝ) A := (hq (k,s) (List.mem_cons_self ..)).2
    have hv (a) (h : a ∈ q) := hq a (List.mem_cons_of_mem _ h)
    have hz : patchPrice β (q++p) ≤ 24*A := by
      cases q with
      | nil => exact hp
      | cons a q =>
        obtain ⟨t,u⟩ := a
        have hu : u ≤ A := (hv (t,u) (List.mem_cons_self ..)).2.2
        change 4*u ≤ _
        linarith
    have hh := level_bound (k := k) hs.1 hs.2 hz ha
    let m := (2*(k:ℝ)+1)^4
    have hm : 81 ≤ m := by
      have hh' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
      have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3)
        (show (3:ℝ) ≤ 2*k+1 by linarith) 4
      norm_num at h
      exact h
    have hl := log_nonneg (show 1 ≤ 1+A by linarith)
    have hf := mul_le_mul_of_nonneg_left (ih hv) (show 0 ≤ m by linarith)
    have ht := mul_le_mul_of_nonneg_right hm hl
    rw [budget,multiplicity]
    dsimp only [m] at *
    linarith only [hf,hh,ht,hm,hl]

/-- Joint finite-temperature comparison on a prescribed output stencil.
Any finite earlier history can serve as the starting law. -/
theorem variational (ha : 1 ≤ A) (hp : patchPrice β p ∈ Set.Icc (0:ℝ) (24*A))
    (hq : ∀ a ∈ q, 1 ≤ a.1 ∧ a.2 ∈ Set.Icc (0:ℝ) A)
    (D : Finset (Edge n)) (V : Config n) :
    |price D (evolve β n (q ++ p)) V - sInf (trials β p n q D V)| ≤
      (ends D).card * ((multiplicity q - 1) * (128 + 20*log (1+A))) := by
  have hc := compare (inv_pos.mpr (show 0 < A by linarith)) (inv_le_one_of_one_le₀ ha)
    hp.1 (fun a h => (hq a h).2.1) D V
  have he := mul_le_mul_of_nonneg_left (budget_bound ha hp.2 hq)
    (show (0:ℝ) ≤ (ends D).card by positivity)
  obtain ⟨c,hc',hl⟩ := hc.2
  let a := price D (evolve β n (q ++ p)) V
  let b := (ends D).card * budget β A⁻¹ p q
  have hh (t) (ht : t ∈ trials β p n q D V) : a - b ≤ t :=
    sub_le_iff_le_add.mpr (hc.1 t ht)
  have hlo := le_csInf (show (trials β p n q D V).Nonempty from ⟨c,hc'⟩) hh
  have hhi := csInf_le (show BddBelow (trials β p n q D V) from ⟨a-b,hh⟩) hc'
  change c ≤ a + b at hl
  change |a - _| ≤ _
  apply le_trans _ he
  change |a - _| ≤ b
  rw [abs_le]
  constructor <;> linarith only [hl,hhi,hlo]

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.HaarVolume.MarginalAction
