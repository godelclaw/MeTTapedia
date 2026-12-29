import Mettapedia.QuantumTheory.YangMills.CenteredTileVariation

/-!
# A cubic correction at the quadratic endpoint

Keep the squared differences of neighboring signed tiles until both
orders of the edge terms have been summed. A local cubic correction
then suffices for the nonlinear error. The coefficient is independent
of all four periods and both masks.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Quaternion Classical BigOperators

namespace Mettapedia.QuantumTheory.YangMills.CenteredTileBound.Exchange

open CenteredConnectors CenteredWords SU2CenteredBlock
open SU2WilsonBlockPilot (SU2)
open Mettapedia.Combinatorics.PolymerGas.CoverBox (box)
open SU2WilsonCoordinates (norm_quaternion)

variable {k : ℕ} {n : Axis → ℕ}

def stripFactor (k : ℕ) := (4*(k:ℝ)*(2*k+1))^2

theorem strip_nn (k : ℕ) : 0 ≤ stripFactor k := sq_nonneg _

theorem front_le (V : Field (Box n) SU2) (x : Box n) (i j : Axis) :
    front V x i j ≤ 2 := by
  unfold front curve gap
  exact (norm_sub_le _ _).trans (by rw [norm_quaternion,norm_quaternion]; norm_num)

variable (U : Field (Box (dilate k n)) SU2) (V : Field (Box n) SU2)

theorem spread_le {x y : Box n} {d : ℝ} (hd : 0 ≤ d)
    (hu : localBound (unit _) (anchor k n x) k U d)
    (hy : near (unit _) (anchor k n x) (2*k+1) (anchor k n y)) (i : Axis) :
    dispersion k n U y i ≤ stripFactor k * d^2 := by
  unfold stripFactor
  rw [← mul_pow]
  refine expect_le (paths_available k) fun p hp => ?_
  let a := (i,false)
  change gap (path _ k U (anchor k n y) a p)
    (run _ U (anchor k n y) (cross k a)) ^2 ≤ _
  rw [reference]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  have hc := length_connector hp
  refine (strip _ _ _ a (connector p) (2*k+1) (d := d) ?_).trans ?_
  · obtain ⟨w,hw,he⟩ := hy
    rintro z ⟨v,hv,rfl⟩
    exact hu _ ⟨w ++ v,by rw [List.length_append]; omega,by simp [← he,lengthVec,add_assoc]⟩ i
  · have hh := Nat.cast_le (α := ℝ) |>.mpr hc
    push_cast at hh ⊢
    gcongr

def localFactor (k : ℕ) :=
  32*coefficient k + 4 + 128*coefficient k*(stripFactor k)^2 + 12*stripFactor k

theorem local_pos (k : ℕ) : 0 < localFactor k := by
  have := coefficient_pos k
  have := strip_nn k
  unfold localFactor
  positivity

/-- Use the better of the two deviation bounds on either side of one.
This keeps the cubic cost even when the patch is unrestricted. -/
theorem cubic_inc {d : ℝ} (hd : 0 ≤ d) {x : Box n} {i : Axis}
    (h : dispersion k n U x i ≤ stripFactor k * d^2) :
    ‖increment k n U V x i‖^2 ≤
        noise (rectangle k n) U V x i ^2 + stripFactor k ^ 2 * d^3 := by
  rcases le_total d 1 with h₁|h₁
  · refine (inc U V x i).1.trans (add_le_add le_rfl ?_)
    refine (pow_le_pow_left₀ (spread_nn _ _ _) h 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left
      (by nlinarith only [mul_le_mul_of_nonneg_right h₁ (pow_nonneg hd 3)]) (sq_nonneg _)
  · refine (inc U V x i).2.trans (add_le_add le_rfl (h.trans ?_))
    have hc : stripFactor k ≤ stripFactor k ^ 2 := by
      by_cases h₀ : k = 0
      · simp [h₀,stripFactor]
      have hk : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
      have hs : 1 ≤ stripFactor k := by
        unfold stripFactor
        exact one_le_pow₀ (by nlinarith)
      exact le_self_pow₀ hs (by norm_num)
    exact mul_le_mul hc (by nlinarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg d)])
      (sq_nonneg _) (sq_nonneg _)

private theorem arithmetic {J c d v N e r : ℝ}
    (hJ : 0 ≤ J) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hv : 0 ≤ v) (hv' : v ≤ 2) (hn : 0 ≤ N)
    (he : e ≤ N + 2*c^2*d^3) (hr : r ≤ N+3*c*d^2) :
    32*J*e+2*v*r ≤ (32*J+4)*N+(64*J*c^2+6*c)*(v^3+d^3) := by
  have hvd : v*d^2 ≤ v^3+d^3 := by
    rcases le_total v d with h|h
    · nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg d),pow_nonneg hv 3]
    · nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd h 2) hv,pow_nonneg hd 3]
  have h4 : d^3 ≤ v^3+d^3 := le_add_of_nonneg_left (pow_nonneg hv 3)
  linarith only [mul_le_mul_of_nonneg_left he hJ,mul_le_mul_of_nonneg_left hr hv,
    mul_le_mul_of_nonneg_right hv' hn,mul_le_mul_of_nonneg_left hvd hc,
    mul_le_mul_of_nonneg_left h4 (mul_nonneg hJ (sq_nonneg c))]

theorem ordered {x : Box n} {d : ℝ} (hd : 0 ≤ d)
    (hu : localBound (unit _) (anchor k n x) k U d) (i j : Axis) :
    bill k n U V x i j ≤ (32*coefficient k+4)*localNoise k n U V x i j +
      (64*coefficient k*(stripFactor k)^2 + 6*stripFactor k)*((front V x i j)^3+d^3) := by
  have ha := spread_le U hd hu (y := x) ⟨[],by simp,by simp [lengthVec]⟩ i
  have hb := spread_le U hd hu (y := x+unit n i) ⟨cross k (i,false), by simp [cross], by
    rw [show anchor k n (x+unit n i) = anchor k n x + vector (unit _) k (i,false)
      from (rectangle k n).step x i]
    simp [cross,lengthVec,CenteredWords.vector]⟩ j
  refine arithmetic (coefficient_pos k).le (strip_nn k) hd (front_nn _ _ _ _)
    (front_le _ _ _ _) (add_nonneg (sq_nonneg _) (sq_nonneg _)) ?_ ?_
  · unfold localNoise
    linarith only [cubic_inc U V hd ha,cubic_inc U V hd hb]
  · refine (rest_bound U V x i j).trans ?_
    unfold localSpread
    linarith only [ha,hb]

def faces (V : Field (Box n) SU2) (H : Finset (Box n)) (p : ℕ) :=
  ∑ i, ∑ j, ∑ x ∈ H, (front V x i j)^p

def incidences (k : ℕ) (n : Axis → ℕ) (U : Field (Box (dilate k n)) SU2)
    (V : Field (Box n) SU2) (H : Finset (Box n)) :=
  ∑ i, ∑ j, ∑ x ∈ H, (localNoise k n U V x i j + localNoise k n U V x j i)

def dissipation (k : ℕ) (n : Axis → ℕ) (U : Field (Box (dilate k n)) SU2)
    (V : Field (Box n) SU2) (P : Finset (Box (dilate k n))) (H : Finset (Box n))
    [∀ i, NeZero (n i)] :=
  ∑ i, ∑ j, ∑ x, loss k n U V P H x i j

theorem faces_nn (H : Finset (Box n)) (p : ℕ) : 0 ≤ faces V H p :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    pow_nonneg (front_nn _ _ _ _) _

theorem bills {x : Box n} {d : ℝ} (hd : 0 ≤ d)
    (hu : localBound (unit _) (anchor k n x) k U d) (i j : Axis) :
    bill k n U V x i j + bill k n U V x j i ≤ localFactor k *
      (localNoise k n U V x i j + localNoise k n U V x j i + (front V x i j)^3 + d^3) := by
  have hh := ordered U V hd hu j i
  rw [front_swap V x i j] at hh
  refine (add_le_add (ordered U V hd hu i j) hh).trans ?_
  have h0 := coefficient_pos k
  have h1 := strip_nn k
  have h2 := front_nn V x i j
  have h3 (a b) : 0 ≤ localNoise k n U V x a b := add_nonneg (sq_nonneg _) (sq_nonneg _)
  unfold localFactor
  linarith only [mul_nonneg (show 0 ≤ 32*coefficient k+4 by positivity)
      (add_nonneg (pow_nonneg h2 3) (pow_nonneg hd 3)),
    mul_nonneg (show 0 ≤ 128*coefficient k*(stripFactor k)^2+12*stripFactor k by positivity)
      (add_nonneg (h3 i j) (h3 j i))]

variable (P : Finset (Box (dilate k n))) (H : Finset (Box n)) [∀ i, NeZero (n i)]

def overlap (k : ℕ) := (2*(patchRadius k:ℝ)+1)^4
def neighborhoodFactor (k : ℕ) := 16 * overlap k * localFactor k

theorem neighborhood_nn (k : ℕ) : 0 ≤ neighborhoodFactor k :=
  mul_nonneg (mul_nonneg (by norm_num) (by unfold overlap; positivity)) (local_pos k).le

theorem local_controls_at {r : ℝ} (hr : 0 ≤ r)
    (hin : ∀ x ∈ H, box (patchRadius k) (anchor k n x) ⊆ P)
    (hu : ∀ y ∈ P, ∀ i j, front U y i j ≤ r) :
    ∃ d : Box n → ℝ, (∀ x ∈ H, 0 ≤ d x ∧ d x ≤ r ∧ localBound (unit _)
      (anchor k n x) k U (d x)) ∧ ∑ x ∈ H, d x ^3 ≤ overlap k * faces U P 3 := by
  let u := fun i j (y : Box (dilate k n)) => if y ∈ P then front U y i j else 0
  have hn : ∀ i j y, 0 ≤ u i j y :=
    fun i j y => by unfold u; split <;> [exact front_nn _ _ _ _; exact le_rfl]
  let g (x : Box n) := patch k u (anchor k n x) 3
  have hg (x) : 0 ≤ g x := patch_nn _ hn _ _
  refine ⟨fun x => min r (g x),?_,?_⟩
  · intro x hx
    refine ⟨le_min hr (hg _),min_le_left _ _,on_box _ _ _ ?_⟩
    intro y hy i j
    have hh := le_patch hn hy i j (show (0:ℝ)<3 by norm_num)
    rw [show u i j y = front U y i j from ite_eq_left (hin x hx hy)] at hh
    exact le_min (hu _ (hin x hx hy) _ _) hh
  · have hh := patch_cost k hn (show (0:ℝ)<3 by norm_num)
    simp only [Real.rpow_ofNat] at hh
    refine (sum_le_sum (s := H) fun x _ =>
      pow_le_pow_left₀ (le_min hr (hg x)) (min_le_right r (g x)) 3).trans
      ((sum_le_sum_of_subset_of_nonneg (subset_univ H) fun x _ _ => pow_nonneg (hg x) 3).trans ?_)
    refine hh.trans_eq ?_
    simp [u,ite_pow,faces,overlap]

theorem local_controls (hin : ∀ x ∈ H, box (patchRadius k) (anchor k n x) ⊆ P)
    (hu : ∀ y ∈ P, ∀ i j, front U y i j ≤ 1) :
    ∃ d : Box n → ℝ, (∀ x ∈ H, 0 ≤ d x ∧ d x ≤ 1 ∧ localBound (unit _)
      (anchor k n x) k U (d x)) ∧ ∑ x ∈ H, d x ^3 ≤ overlap k * faces U P 3 :=
  local_controls_at U P H zero_le_one hin hu

/-- Unrestricted nonlinear errors, charged to cubic curvatures on the
two layers and squared discrepancies, with the original constants. -/
theorem total_bills (hin : ∀ x ∈ H, box (patchRadius k) (anchor k n x) ⊆ P) :
    (∑ i, ∑ j, ∑ x ∈ H, (bill k n U V x i j + bill k n U V x j i)) ≤
      localFactor k * (incidences k n U V H + faces V H 3) + neighborhoodFactor k * faces U P 3 := by
  obtain ⟨d,hd,hcost⟩ := local_controls_at U P H (by norm_num : (0:ℝ) ≤ 2) hin
    (fun y _ i j => front_le U y i j)
  have hh (i j) := sum_le_sum (s := H) (fun x hx =>
    bills U V (hd x hx).1 (hd x hx).2.2 i j)
  have hs := sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun j _ => hh i j))
  have hn : (∑ _ : Axis, ∑ _ : Axis, ∑ x ∈ H, d x ^3) = 16 * ∑ x ∈ H, d x ^3 := by
    simp [Axis]; ring
  simp only [sum_add_distrib,← mul_sum,hn] at hs
  unfold faces incidences neighborhoodFactor
  simp only [sum_add_distrib]
  unfold faces at hcost
  linarith only [hs,mul_le_mul_of_nonneg_left hcost (local_pos k).le]

theorem combined (hk : 1 ≤ k)
    (hin : ∀ x ∈ H, box (patchRadius k) (anchor k n x) ⊆ P) :
    faces V H 2 + dissipation k n U V P H / 2 ≤ faces U P 2 +
      localFactor k * (incidences k n U V H + faces V H 3) + neighborhoodFactor k * faces U P 3 := by
  have hs := sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun j _ => balance U V P H hk hin i j))
  simp only [sum_add_distrib,← sum_div] at hs
  have hb := total_bills U V P H hin
  simp only [sum_add_distrib] at hb
  unfold faces dissipation
  unfold faces at hb
  linarith only [hs,hb]

def correction (k : ℕ) := 32*(localFactor k + neighborhoodFactor k)

theorem correction_pos (k : ℕ) : 0 < correction k :=
  mul_pos (by norm_num) (add_pos_of_pos_of_nonneg (local_pos k) (neighborhood_nn k))

private theorem pay {v w D N u z B C d : ℝ} (hb : 0 ≤ B) (hc : 0 ≤ C)
    (hw : 0 ≤ w) (hD : 0 ≤ D)
    (hd : 4*d*(32*(B+C)+C) ≤ 1/4) (h : v+D/2 ≤ u+B*(N+w)+C*z)
    (hz : z ≤ 8/9*w+4*d*D) :
    v-32*(B+C)*w + D/4 + (32*(B+C)/16)*w ≤ u-32*(B+C)*z+B*N := by
  linarith only [h, mul_le_mul_of_nonneg_right hd hD, mul_nonneg hb hw, mul_nonneg hc hw,
    mul_le_mul_of_nonneg_left hz (show 0 ≤ 32*(B+C)+C by positivity)]

theorem dissipation_nn : 0 ≤ dissipation k n U V P H :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => debit_nn _ _ _

/-- The corrected quadratic action pays for a quarter of the square loss
and one sixteenth of the cubic correction on the output. Only the fine
field is restricted. -/
theorem reserve (hk : 1 ≤ k) (hin : ∀ x ∈ H, box (patchRadius k) (anchor k n x) ⊆ P)
    {d : ℝ} (hd : 0 ≤ d) (_hd' : d ≤ 1) (hs : 4*d*(correction k+neighborhoodFactor k) ≤ 1/4)
    (hu : ∀ y ∈ P, ∀ i j, front U y i j ≤ d) :
    faces V H 2 - correction k * faces V H 3 + dissipation k n U V P H / 4 +
      (correction k/16)*faces V H 3 ≤
    faces U P 2 - correction k * faces U P 3 + localFactor k * incidences k n U V H := by
  have hh := combined U V P H hk hin
  refine pay (local_pos k).le (neighborhood_nn k) (faces_nn _ _ _)
    (dissipation_nn U V P H) hs hh ?_
  have h := sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun j _ => sum_cubic U V P H hd hu i j))
  simp only [sum_add_distrib,← mul_sum] at h
  have hfrac : 8/area k ≤ 8/9 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (area_large hk)
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_right hfrac (faces_nn V H 3)) le_rfl)

end Mettapedia.QuantumTheory.YangMills.CenteredTileBound.Exchange
