import Mettapedia.QuantumTheory.YangMills.CenteredTileExchange

/-!
# The quadratic loss at a centered block

Complete the square against the signed tile exchanges before estimating
noise. Retain the loss even at the boundary of the set of observed
plaquettes. It controls the difference of the two neighboring open
squares transported along straight crossings. It also recovers a cubic
correction with coefficient strictly below one at every odd side at
least three.
-/

set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical Quaternion RealInnerProductSpace BigOperators

namespace Mettapedia.QuantumTheory.YangMills.CenteredTileBound.Exchange

open CenteredConnectors CenteredWords SU2CenteredBlock
open SU2WilsonBlockPilot (SU2)
open Mettapedia.Combinatorics.PolymerGas.CoverBox (box)
open WilsonPathDispersion (Letter)

def area (k : ℕ) := (2*(k:ℝ)+1)^2
def moves (k : ℕ) := range (2*k+1)
def coefficient (k : ℕ) := (#(paths k):ℝ) * area k

theorem area_pos (k : ℕ) : 0 < area k := by unfold area; positivity

theorem area_large {k : ℕ} (hk : 1 ≤ k) : 9 ≤ area k := by
  have hh : (1:ℝ) ≤ k := by exact_mod_cast hk
  unfold area
  nlinarith

theorem coefficient_pos (k : ℕ) : 0 < coefficient k := by
  have hh := Nat.cast_pos (α := ℝ) |>.mpr (card_pos.mpr (paths_available k))
  exact mul_pos hh (area_pos _)

abbrev Array2 (E : Type) := Choice → ℕ → ℕ → E

def total (k : ℕ) (u : Array2 ℝ) :=
  𝔼 p ∈ paths k, ∑ s ∈ moves k, ∑ r ∈ moves k, u p s r

def debit (k : ℕ) (z : ℍ) (S : Array2 ℍ) :=
  total k (fun p s r => ‖z-area k • S p s r‖^2) / area k

theorem debit_nn (k : ℕ) (z : ℍ) (S : Array2 ℍ) : 0 ≤ debit k z S :=
  div_nonneg (expect_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => sq_nonneg _) (area_pos _).le

theorem single {k : ℕ} (z : ℍ) (S : Array2 ℍ)
    {p : Choice} (hp : p ∈ paths k) {s r : ℕ} (hs : s ∈ moves k) (hr : r ∈ moves k) :
    ‖z-area k • S p s r‖^2 ≤ coefficient k * debit k z S := by
  rw [coefficient,debit,mul_assoc,mul_div_cancel₀ _ (area_pos _).ne',total,card_mul_expect]
  refine le_trans (single_le_sum (f := fun i => ‖z-area k • S p s i‖^2)
    (fun _ _ => sq_nonneg _) hr) ?_
  refine le_trans (single_le_sum (f := fun j => ∑ i ∈ moves k, ‖z-area k • S p j i‖^2)
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) hs) ?_
  exact single_le_sum (f := fun q => ∑ j ∈ moves k, ∑ i ∈ moves k, ‖z-area k • S q j i‖^2)
    (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) hp

theorem complete (k : ℕ) (z : ℍ) (S : Array2 ℍ) :
    debit k z S = ‖z‖^2 + area k * total k (fun p s r => ‖S p s r‖^2) -
      2 * (𝔼 p ∈ paths k, ⟪z,∑ s ∈ moves k, ∑ r ∈ moves k, S p s r⟫) := by
  have he (p : Choice) : ∑ s ∈ moves k, ∑ r ∈ moves k, ‖z-area k • S p s r‖^2 =
      area k * (‖z‖^2 + area k * (∑ s ∈ moves k, ∑ r ∈ moves k, ‖S p s r‖^2) -
        2*⟪z,∑ s ∈ moves k, ∑ r ∈ moves k, S p s r⟫) := by
    simp only [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (area_pos k),sum_add_distrib,sum_sub_distrib,mul_pow,← mul_sum,
      sum_const,nsmul_eq_mul,← inner_sum,moves,card_range]
    push_cast
    unfold area
    ring
  simp only [debit,total,he,expect_sub_distrib,expect_add_distrib,
    ← mul_expect,expect_const (paths_available k)]
  rw [mul_div_cancel_left₀ _ (area_pos k).ne']

private theorem cubic_point {d a : ℝ} (hd : 0 ≤ d) (ha : 0 < a) {w : ℍ} (hw : ‖w‖ ≤ d)
    (z : ℍ) :
    a * ‖w‖^3 ≤ (8 * ‖z‖^3)/a^2 + 4*d*‖z-a • w‖^2/a := by
  have he := norm_le_norm_sub_add (a • w) z
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha,norm_sub_rev] at he
  by_cases hh : a * ‖w‖ ≤ 2 * ‖z‖
  · have hl := pow_le_pow_left₀ (by positivity) hh 3
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [hl]
  · have hh' : a * ‖w‖ ≤ 2 * ‖z-a • w‖ := by linarith
    have hl := mul_le_mul (pow_le_pow_left₀ (by positivity) hh' 2) hw (norm_nonneg _)
      (sq_nonneg _)
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    rw [le_div_iff₀ ha]
    nlinarith only [hl]

theorem cubic {k : ℕ} (z : ℍ) (S : Array2 ℍ) {d : ℝ} (hd : 0 ≤ d)
    (hu : ∀ p ∈ paths k, ∀ s ∈ moves k, ∀ r ∈ moves k, ‖S p s r‖ ≤ d) :
    area k * total k (fun p s r => ‖S p s r‖^3) ≤
      8 * ‖z‖^3/area k + 4*d*debit k z S := by
  have ha := area_pos k
  have hb : ∀ p ∈ paths k, (area k * ∑ s ∈ moves k, ∑ r ∈ moves k, ‖S p s r‖^3) ≤
      8 * ‖z‖^3/area k + (4*d/area k) *
        ∑ s ∈ moves k, ∑ r ∈ moves k, ‖z-area k • S p s r‖^2 := by
    intro p hp
    simp only [mul_sum]
    refine le_trans (sum_le_sum fun s hs => sum_le_sum fun r hr =>
      cubic_point hd ha (hu p hp s hs r hr) z) ?_
    have he : (∑ _s ∈ moves k, ∑ _r ∈ moves k, 8*‖z‖^3 / area k^2) = 8*‖z‖^3/area k := by
      simp only [sum_const,nsmul_eq_mul,moves,card_range]
      push_cast
      unfold area
      field_simp
    rw [← he]
    simp only [sum_add_distrib,← mul_sum,← sum_div]
    exact le_of_eq (by ring)
  refine le_trans ?_ ((expect_le_expect hb).trans_eq ?_)
  · rw [total,mul_expect]
  · rw [expect_add_distrib,expect_const (paths_available k), ← mul_expect,debit,total]
    ring

private theorem matching (z z' f g u v : ℍ) (d : ℝ)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (he : f*v = u*g) :
    ‖z*v-u*z'‖^2 ≤ 2*(‖z-d • f‖^2 + ‖z'-d • g‖^2) := by
  have hh : z*v-u*z' = (z-d • f)*v - u*(z'-d • g) := by
    rw [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,he]
    abel
  rw [hh]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
  rw [norm_mul,norm_mul,hu,hv,one_mul,mul_one]
  nlinarith [sq_nonneg (‖z-d • f‖-‖z'-d • g‖)]

variable {X : Type} [AddCommGroup X]

/-- The factor 2 accounts for the two end squares of the edge. -/
theorem compare_straight (e : Axis → X) (U : Field X SU2) (P : Finset X)
    (x : X) (a : Letter) (i : Axis) {k : ℕ} (hk : 1 ≤ k) (z z' : ℍ) :
    let b := (i,false)
    let y := x + vector e k b
    ‖z*straight e k U (y+vector e k a) b - straight e k U x b*z'‖^2 ≤
      2 * coefficient k * (debit k z (kept e k U P x a b) + debit k z' (kept e k U P y a b)) := by
  let b := (i,false)
  let y := x + vector e k b
  have hz : 0 ∈ moves k := mem_range.mpr (by omega)
  have he := single z (kept e k U P x a b) (offset_mem hk i)
    (show 2*k ∈ moves k from mem_range.mpr (by omega)) hz
  have hf := single z' (kept e k U P y a b) (origin_mem _) hz hz
  refine (matching z z' _ _ _ _ (area k) (norm_straight _ _ _ _ _)
    (norm_straight _ _ _ _ _) (shared_kept e U P x a i k)).trans ?_
  rw [mul_assoc,mul_add (coefficient k)]
  exact mul_le_mul_of_nonneg_left (add_le_add he hf) (by norm_num)

variable {n : Axis → ℕ} {k : ℕ}

/-- A signed, open square with the observable supported on H. -/
def observed (V : Field (Box n) SU2) (H : Finset (Box n)) (x : Box n) (i j : Axis) :=
  if x ∈ H then square (unit n) V x (i,false) (j,false) else 0

def loss (k : ℕ) (n : Axis → ℕ) (U : Field (Box (dilate k n)) SU2)
    (V : Field (Box n) SU2) (P : Finset (Box (dilate k n))) (H : Finset (Box n))
    (x : Box n) (i j : Axis) :=
  debit k (observed V H x i j)
    (kept (unit _) k U P (anchor k n x) (i,false) (j,false))

theorem observed_swap (V : Field (Box n) SU2) (H : Finset (Box n)) (x : Box n) (i j : Axis) :
    observed V H x j i = -observed V H x i j := by
  unfold observed
  rw [swap_square]
  split <;> simp


theorem observed_norm (V : Field (Box n) SU2) (H : Finset (Box n)) (x : Box n) (i j : Axis) :
    ‖observed V H x i j‖ = if x ∈ H then front V x i j else 0 := by
  unfold observed front
  split
  · exact norm_square _ _ _ _ _
  · simp

theorem front_swap (V : Field (Box n) SU2) (x : Box n) (i j : Axis) :
    front V x j i = front V x i j := by
  rw [front,front,← norm_square,swap_square,norm_neg,norm_square]

theorem total_kept (U : Field (Box n) SU2) (P : Finset (Box n))
    (k : ℕ) (x : Box n) (i j : Axis) (f : ℝ → ℝ) (hf : f 0 = 0) :
    total k (fun p s r => f ‖kept (unit n) k U P x (i,false) (j,false) p s r‖) =
      tileSum (unit n) k (fun y => if y ∈ P then f (front U y i j) else 0) x
        (j,false) (i,false) := by
  refine expect_congr rfl fun p _ => sum_congr rfl fun s _ => sum_congr rfl fun r hr => ?_
  change f ‖kept (unit n) k U P x (i,false) (j,false) p s r‖ =
    if base (unit n) x (i,false) (j,false) p s r ∈ P then
      f (front U (base (unit n) x (i,false) (j,false) p s r) i j) else 0
  rw [kept]
  split
  · rw [sample_norm _ _ _ _ _ _ _ _ (mem_range.mp hr)]
    rfl
  · rw [norm_zero,hf]

private theorem inner_expect (k : ℕ) (z : ℍ) (S : Choice → ℍ) :
    (𝔼 p ∈ paths k, ⟪z,S p⟫) = ⟪z,𝔼 p ∈ paths k, S p⟫ := by
  rw [expect_eq_sum_div_card,expect, ← NNRat.cast_smul_eq_nnqsmul ℝ,
    real_inner_smul_right,inner_sum]
  simp [div_eq_inv_mul]

def joint (k : ℕ) (n : Axis → ℕ) (U : Field (Box (dilate k n)) SU2)
    (x : Box n) (i j : Axis) :=
  𝔼 p ∈ paths k, across (unit _) k U (anchor k n x) (i,false) (j,false) p

theorem joint_swap (U : Field (Box (dilate k n)) SU2) (x : Box n) (i j : Axis) :
    joint k n U x j i = -joint k n U x i j := by
  rw [joint,joint,← expect_neg_distrib]
  exact expect_congr rfl fun _ _ => swap_across _ _ _ _ _ _ _

def differenceTerm (k : ℕ) (n : Axis → ℕ) (U : Field (Box (dilate k n)) SU2)
    (V : Field (Box n) SU2) (H : Finset (Box n)) (x : Box n) (i j : Axis) :=
  2*⟪observed V H x i j,square (unit n) V x (i,false) (j,false)-joint k n U x i j⟫

variable (U : Field (Box (dilate k n)) SU2) (V : Field (Box n) SU2)
    (P : Finset (Box (dilate k n))) (H : Finset (Box n))

theorem local_eq (hin : ∀ x ∈ H, box (patchRadius k) (anchor k n x) ⊆ P)
    (x : Box n) (i j : Axis) :
    loss k n U V P H x i j =
      area k * tileSum (unit _) k (fun y => if y ∈ P then (front U y i j)^2 else 0)
        (anchor k n x) (j,false) (i,false) -
      ‖observed V H x i j‖^2 + differenceTerm k n U V H x i j := by
  rw [loss,complete,total_kept U P k _ i j (fun z => z^2) (by norm_num),differenceTerm]
  by_cases hx : x ∈ H
  · have he (p : Choice) (hp : p ∈ paths k) :
        ∑ s ∈ moves k, ∑ r ∈ moves k,
          kept (unit _) k U P (anchor k n x) (i,false) (j,false) p s r =
        across (unit _) k U (anchor k n x) (i,false) (j,false) p := by
      refine Eq.trans ?_ (samples _ _ _ _ _ _ _)
      refine sum_congr rfl fun s hs => sum_congr rfl fun r hr => ?_
      exact ite_eq_left (hin x hx (rectangle_in _ _ hp hs hr _ _))
    rw [inner_expect,expect_congr rfl he]
    simp only [observed,ite_eq_left hx,joint,inner_sub_right,real_inner_self_eq_norm_sq]
    ring
  · simp [observed,hx]

variable [∀ i, NeZero (n i)]

theorem global_eq (hin : ∀ x ∈ H, box (patchRadius k) (anchor k n x) ⊆ P) (i j : Axis) :
    (∑ x ∈ H, (front V x i j)^2) + (∑ x, loss k n U V P H x i j) =
      (∑ y ∈ P, (front U y i j)^2) + ∑ x, differenceTerm k n U V H x i j := by
  simp only [local_eq U V P H hin,observed_norm,sum_add_distrib,sum_sub_distrib,
    ← mul_sum,tile_mass]
  rw [show (2*(k:ℝ)+1)^2 = area k from rfl, mul_div_cancel₀ _ (area_pos _).ne']
  simp [ite_pow]
  ring

theorem sum_cubic {d : ℝ} (hd : 0 ≤ d)
    (hu : ∀ y ∈ P, ∀ i j, front U y i j ≤ d) (i j : Axis) :
    ∑ y ∈ P, (front U y i j)^3 ≤ 8 / area k * ∑ x ∈ H, (front V x i j)^3 +
        4*d * ∑ x, loss k n U V P H x i j := by
  have hh (x : Box n) := cubic (k := k) (observed V H x i j)
    (kept (unit _) k U P (anchor k n x) (i,false) (j,false)) hd (by
      intro p hp s hs r hr
      rw [kept]
      split
      · next h => rw [sample_norm _ _ _ _ _ _ _ _ (mem_range.mp hr)]; exact hu _ h _ _
      · rwa [norm_zero])
  have he := sum_le_sum (s := univ) (fun x _ => hh x)
  simp only [total_kept U P k _ i j (fun z => z^3) (by norm_num),← mul_sum,tile_mass,
    ← sum_div,sum_add_distrib,observed_norm] at he
  rw [show (2*(k:ℝ)+1)^2 = area k from rfl,mul_div_cancel₀ _ (area_pos _).ne'] at he
  simpa [loss,ite_pow,← sum_filter,div_mul_eq_mul_div] using he

theorem sum_swap (hin : ∀ x ∈ H, box (patchRadius k) (anchor k n x) ⊆ P) (i j : Axis) :
    ∑ x, loss k n U V P H x j i = ∑ x, loss k n U V P H x i j := by
  have he (x : Box n) : differenceTerm k n U V H x j i =
      differenceTerm k n U V H x i j := by
    rw [differenceTerm,differenceTerm,observed_swap,swap_square _ _ _ (i,false) (j,false), joint_swap,
      neg_sub_neg,← neg_sub,inner_neg_right,inner_neg_left,neg_neg]
  have h := global_eq U V P H hin j i
  simp only [he,front_swap V _ i j,front_swap U _ i j] at h
  exact add_left_cancel (h.trans (global_eq U V P H hin i j).symm)

end Mettapedia.QuantumTheory.YangMills.CenteredTileBound.Exchange
