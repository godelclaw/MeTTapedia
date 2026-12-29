import Mettapedia.QuantumTheory.YangMills.CenteredTileEnergy

/-!
# A quadratic estimate on a band of plaquette chords

Test the signed edge identity with the negative of a radial threshold.
Distance to the ball at radius t on the input is compared to distance
at radius a²t on the output. The signed loss estimate has the same
constants at every t, even with arbitrary masks.
-/

set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical Quaternion RealInnerProductSpace BigOperators

namespace Mettapedia.QuantumTheory.YangMills.CenteredTileBound.Exchange

open CenteredConnectors CenteredWords SU2CenteredBlock
open SU2WilsonBlockPilot (SU2)
open Mettapedia.Combinatorics.PolymerGas.CoverBox (box)

namespace SquareTest

def ratio (t x : ℝ) := excess t x / x

variable {t : ℝ}

theorem tail_zero (ht : 0 ≤ t) : excess t 0 = 0 := max_eq_right (by linarith)

theorem tail_le (ht : 0 ≤ t) {x : ℝ} (hx : 0 ≤ x) : excess t x ≤ x :=
  max_le (sub_le_self x ht) hx

theorem ratio_spec (ht : 0 ≤ t) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ ratio t x ∧ ratio t x ≤ 1 ∧ ratio t x * x = excess t x := by
  rcases hx.eq_or_lt with h|h
  · subst x
    simp [ratio,tail_zero ht]
  exact ⟨div_nonneg (le_max_right _ _) hx, (div_le_one h).mpr (tail_le ht hx),
    div_mul_cancel₀ _ h.ne'⟩

private theorem angular {a b : ℝ} (z y : ℍ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ‖a • z - b • y‖^2 = (a * ‖z‖ - b * ‖y‖)^2 +
      2 * a * b * (‖z‖ * ‖y‖ - ⟪z,y⟫) := by
  rw [norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,norm_smul,norm_smul,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb]
  ring

theorem radial_nonexpanding (ht : 0 ≤ t) (z y : ℍ) :
    ‖ratio t ‖z‖ • z - ratio t ‖y‖ • y‖ ≤ ‖z-y‖ := by
  obtain ⟨az,bz,cz⟩ := ratio_spec ht (norm_nonneg z)
  obtain ⟨ay,by',cy⟩ := ratio_spec ht (norm_nonneg y)
  have he : |excess t ‖z‖ - excess t ‖y‖| ≤ |‖z‖ - ‖y‖| := by
    unfold excess
    rw [abs_le]
    have h₁ := le_abs_self (‖z‖-‖y‖)
    have h₂ := neg_le_abs (‖z‖-‖y‖)
    have h₃ := abs_nonneg (‖z‖-‖y‖)
    simp only [max_def]
    split_ifs <;> constructor <;> linarith
  have hh : (excess t ‖z‖ - excess t ‖y‖)^2 ≤ (‖z‖ - ‖y‖)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) he 2
  have hc := mul_le_mul bz by' ay zero_le_one
  have hd := mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr (real_inner_le_norm z y))
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [angular _ _ az ay,cz,cy,norm_sub_sq_real]
  linarith only [hh,hd]

/-- The negative sign tests the displacement towards smaller input chords. -/
def inward (t : ℝ) (ht : 0 ≤ t) : SquareTest where
  read z := -(ratio t ‖z‖ • z)
  zero := by simp
  swap z := by simp
  frames := by
    intro u v hu hv z y
    rw [neg_mul,mul_neg,smul_mul_assoc,mul_smul_comm,neg_sub_neg,norm_sub_rev]
    simpa only [norm_mul,hu,hv,one_mul,mul_one] using radial_nonexpanding ht (z*v) (u*y)

theorem inward_size (ht : 0 ≤ t) (z : ℍ) :
    ‖(inward t ht).read z‖ = excess t ‖z‖ := by
  obtain ⟨h,_,he⟩ := ratio_spec ht (norm_nonneg z)
  simp only [inward,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg h,he]

theorem inward_ball (ht : 0 ≤ t) (z : ℍ) :
    ‖z + (inward t ht).read z‖ ≤ t := by
  obtain ⟨_,h,he⟩ := ratio_spec ht (norm_nonneg z)
  have hz : z + (inward t ht).read z = (1 - ratio t ‖z‖) • z := by
    rw [sub_smul,one_smul,sub_eq_add_neg]
    rfl
  rw [hz,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h),sub_mul,one_mul,he]
  linarith only [show ‖z‖ - t ≤ excess t ‖z‖ from le_max_left _ _]

end SquareTest

open SquareTest

variable {k : ℕ} {n : Axis → ℕ} {t : ℝ}

private theorem tail_point (k : ℕ) {z : ℍ}
    (hz : ‖z‖ ≤ area k * t) (w : ℍ) :
    area k ^ 2 * excess t ‖w‖ ^ 2 ≤ ‖z - area k • w‖^2 := by
  rw [← mul_pow]
  apply pow_le_pow_left₀ (mul_nonneg (area_pos _).le (le_max_right _ _))
  have ha := norm_sub_norm_le (area k • w) z
  rw [norm_sub_rev,norm_smul,Real.norm_eq_abs,abs_of_pos (area_pos k)] at ha
  rw [mul_max_of_nonneg _ _ (area_pos k).le,mul_zero]
  exact max_le (by linarith) (norm_nonneg _)

theorem tail_samples (k : ℕ) (ht : 0 ≤ t) (z : ℍ) (S : Array2 ℍ) :
    area k * total k (fun p s r => excess t ‖S p s r‖ ^ 2) ≤
      debit k (z+(inward (area k * t) (mul_nonneg (area_pos _).le ht)).read z) S := by
  rw [debit,le_div_iff₀ (area_pos _),mul_right_comm,← sq,total,total,Finset.mul_expect]
  refine expect_le_expect fun p _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun s _ => ?_
  rw [mul_sum]
  exact sum_le_sum fun r _ => tail_point _ (inward_ball _ _) _

theorem shift_debit (k : ℕ) (z y : ℍ) (S : Array2 ℍ) :
    debit k (z+y) S = debit k z S + ‖y‖^2 +
      2 * ⟪y,z - 𝔼 p ∈ paths k, ∑ s ∈ moves k, ∑ r ∈ moves k, S p s r⟫ := by
  have he (f : Choice → ℍ) : (𝔼 p ∈ paths k, ⟪y,f p⟫) = ⟪y,𝔼 p ∈ paths k, f p⟫ := by
    rw [expect_eq_sum_div_card,expect, ← NNRat.cast_smul_eq_nnqsmul ℝ,
      real_inner_smul_right,inner_sum]
    simp [div_eq_inv_mul]
  rw [complete,complete,norm_add_sq_real,real_inner_comm y z,inner_sub_right]
  simp only [inner_add_left,expect_add_distrib,he]
  ring

variable (U : Field (Box (dilate k n)) SU2) (V : Field (Box n) SU2)
    (P : Finset (Box (dilate k n))) (H : Finset (Box n))

theorem tail_local (hin : ∀ x ∈ H, box (patchRadius k) (anchor k n x) ⊆ P)
    (ht : 0 ≤ t) (x : Box n) (i j : Axis) :
    let T := inward (area k * t) (mul_nonneg (area_pos _).le ht)
    area k * tileSum (unit _) k (fun y => if y ∈ P then excess t (front U y i j)^2 else 0)
        (anchor k n x) (j,false) (i,false) ≤
      loss k n U V P H x i j + excess (area k * t) ‖observed V H x i j‖ ^ 2 +
      T.pairing k n U V H x i j := by
  have he := tail_samples k ht (observed V H x i j)
    (kept (unit _) k U P (anchor k n x) (i,false) (j,false))
  rw [total_kept U P k _ i j (fun z => excess t z ^ 2) (by simp [tail_zero ht]),
    shift_debit,inward_size] at he
  refine he.trans (le_of_eq ?_)
  dsimp only [pairing,loss]
  by_cases hx : x ∈ H
  · have hh (p : Choice) (hp : p ∈ paths k) :
        ∑ s ∈ moves k, ∑ r ∈ moves k,
          kept (unit _) k U P (anchor k n x) (i,false) (j,false) p s r =
        across (unit _) k U (anchor k n x) (i,false) (j,false) p := by
      refine Eq.trans ?_ (samples _ _ _ _ _ _ _)
      refine sum_congr rfl fun s hs => sum_congr rfl fun r hr => ?_
      exact ite_eq_left (hin x hx (rectangle_in _ _ hp hs hr _ _))
    rw [expect_congr rfl hh]
    simp only [observed,ite_eq_left hx,joint]
  · simp [observed,hx,SquareTest.zero]

variable [∀ i, NeZero (n i)]

/-- The factor 3/2 keeps the original unthresholded loss. -/
theorem tail_transport (hk : 1 ≤ k)
    (hin : ∀ x ∈ H, box (patchRadius k) (anchor k n x) ⊆ P)
    (ht : 0 ≤ t) (i j : Axis) :
    (∑ y ∈ P, excess t (front U y i j)^2) ≤
      (∑ x ∈ H, excess (area k * t) (front V x i j)^2) +
      (3/2) * (∑ x, loss k n U V P H x i j) +
      ∑ x ∈ H, (bill k n U V x i j + bill k n U V x j i) := by
  have he := sum_le_sum (s := univ) (fun x _ => tail_local U V P H hin ht x i j)
  simp only [← mul_sum,tile_mass,sum_add_distrib,observed_norm] at he
  rw [show (2*(k:ℝ)+1)^2 = area k from rfl, mul_div_cancel₀ _ (area_pos _).ne'] at he
  have ht' := mul_nonneg (area_pos k).le ht
  have hf (x : Box n) :
      excess (area k*t) (if x ∈ H then front V x i j else 0)^2 =
        if x ∈ H then excess (area k*t) (front V x i j)^2 else 0 := by
    split <;> simp [tail_zero ht']
  simp only [hf,← sum_filter,filter_mem_eq_inter,univ_inter] at he
  linarith only [he,pairing_bound U V P H (inward _ ht') hk hin i j]

/-- At every fixed threshold this potential is between two and three
times the squared chord. -/
def bandEnergy (t x : ℝ) := 3 * x^2 - excess t x ^ 2

def bandCharge (d x : ℝ) := if d/2 ≤ x ∧ x ≤ d then x^2/4 else 0

theorem bandEnergy_bounds (ht : 0 ≤ t) {x : ℝ} (hx : 0 ≤ x) :
    2*x^2 ≤ bandEnergy t x ∧ bandEnergy t x ≤ 3*x^2 := by
  unfold bandEnergy
  have hb := pow_le_pow_left₀ (show 0 ≤ excess t x from le_max_right _ _) (tail_le ht hx) 2
  constructor <;> linarith only [hb,sq_nonneg (excess t x)]

theorem band_gain (hk : 1 ≤ k) (ht : 0 ≤ t) (x : ℝ) :
    bandEnergy t x + bandCharge (4*t) x ≤ bandEnergy (area k * t) x := by
  have hh := mul_le_mul_of_nonneg_right (area_large hk) ht
  unfold bandEnergy bandCharge
  split
  · next hx =>
    rw [excess,excess,max_eq_left (by linarith),max_eq_right (by linarith)]
    nlinarith
  · have hl : excess (area k * t) x ≤ excess t x :=
      max_le_max (by linarith) le_rfl
    have hu := pow_le_pow_left₀ (show 0 ≤ excess (area k*t) x from le_max_right _ _) hl 2
    linarith only [hu]

/-- The factor 3 cancels the entire loss when the two inequalities
are combined. This estimate uses the actual signed tile samples. -/
theorem band_plane (hk : 1 ≤ k)
    (hin : ∀ x ∈ H, box (patchRadius k) (anchor k n x) ⊆ P)
    (ht : 0 ≤ t) (i j : Axis) :
    (∑ x ∈ H, (bandEnergy t (front V x i j) + bandCharge (4*t) (front V x i j))) ≤
      (∑ y ∈ P, bandEnergy t (front U y i j)) +
      4 * ∑ x ∈ H, (bill k n U V x i j + bill k n U V x j i) := by
  refine (sum_le_sum (fun x _ => band_gain hk ht (front V x i j))).trans ?_
  simp only [bandEnergy,sum_sub_distrib,← mul_sum]
  linarith only [balance U V P H hk hin i j,tail_transport U V P H hk hin ht i j]

def potential (t : ℝ) (V : Field (Box n) SU2) (H : Finset (Box n)) :=
  ∑ i, ∑ j, ∑ x ∈ H, bandEnergy t (front V x i j)

def occupation (d : ℝ) (V : Field (Box n) SU2) (H : Finset (Box n)) :=
  ∑ i, ∑ j, ∑ x ∈ H, bandCharge d (front V x i j)

omit [∀ i, NeZero (n i)] in
theorem potential_bounds (ht : 0 ≤ t) :
    2 * faces V H 2 ≤ potential t V H ∧ potential t V H ≤ 3 * faces V H 2 := by
  simp only [potential,faces,mul_sum]
  exact ⟨sum_le_sum fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun _ _ =>
      (bandEnergy_bounds ht (front_nn _ _ _ _)).1,
    sum_le_sum fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun _ _ =>
      (bandEnergy_bounds ht (front_nn _ _ _ _)).2⟩

omit [∀ i, NeZero (n i)] in
theorem occupation_nn (d : ℝ) : 0 ≤ occupation d V H := by
  refine sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => ?_
  unfold bandCharge
  split <;> positivity

/-- All input and output fields and all thresholds are allowed. The
boundary discrepancy uses exactly the links on the output rim. -/
theorem band_step (hk : 1 ≤ k)
    (hin : ∀ x ∈ H, box (patchRadius k) (anchor k n x) ⊆ P) (ht : 0 ≤ t) :
    potential t V H + occupation (4*t) V H ≤ potential t U P +
      4 * (localFactor k * (16 * patchNoise k n U V H + faces V H 3) +
        neighborhoodFactor k * faces U P 3) := by
  have hh := sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun j _ => band_plane U V P H hk hin ht i j))
  have hs := total_bills U V P H hin
  simp only [sum_add_distrib,← mul_sum] at hs hh
  unfold potential occupation
  linarith only [hs,hh,mul_le_mul_of_nonneg_left (multiplicity U V H) (local_pos k).le]

/- Between tested steps the cubic cost can grow for a fixed number
of transitions. Only the length of one group enters this estimate. -/

def cubicFactor (k : ℕ) := 2 * (area k + 2 * err k 1)

theorem cubicFactor_pos (k : ℕ) : 0 < cubicFactor k := by
  have ha := area_pos k
  unfold cubicFactor err
  positivity

private theorem to_cube {v f d a b c e : ℝ} (hf : 0 ≤ f)
    (hd : 0 ≤ d) (hv : 0 ≤ v) (hv' : v ≤ 2)
    (hh : v ≤ f*d/2 + (a+b+(c+e))) :
    v^3 ≤ 32 * (a^2+b^2+(c^2+e^2)) + f^3 * d^3 := by
  rcases le_total v (f*d) with h|h
  · have hm := pow_le_pow_left₀ hv h 3
    rw [mul_pow] at hm
    exact hm.trans (le_add_of_nonneg_left (by positivity))
  · have hm : v ≤ 2*(a+b+(c+e)) := by linarith
    have hh' : v^2 ≤ 16*(a^2+b^2+(c^2+e^2)) := by
      nlinarith only [pow_le_pow_left₀ hv hm 2, sq_nonneg (a-b), sq_nonneg (c-e),
        sq_nonneg (a+b-(c+e))]
    nlinarith only [hh',mul_le_mul_of_nonneg_right hv' (sq_nonneg v),
      mul_nonneg (pow_nonneg hf 3) (pow_nonneg hd 3)]

omit [∀ i, NeZero (n i)] in
theorem cubic_square {x : Box n} {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 2)
    (hu : localBound (unit _) (anchor k n x) k U d) (i j : Axis) :
    (front V x i j)^3 ≤ 32 * (localNoise k n U V x i j + localNoise k n U V x j i) +
        cubicFactor k ^ 3 * d^3 := by
  have ht : tileSum (unit _) k (fun y => front U y i j)
      (anchor k n x) (i,false) (j,false) ≤ area k * d := by
    have he : tileSum (unit _) k (fun _ => d) (anchor k n x)
        (i,false) (j,false) = area k * d := by
      simp only [tileSum,sum_const,card_range,nsmul_eq_mul,expect_const (paths_available k)]
      push_cast
      unfold area
      ring
    rw [← he]
    refine expect_le_expect fun p hp => sum_le_sum fun u hu' => sum_le_sum fun v hv =>
      hu _ ?_ i (j,false)
    refine ⟨connector p ++ List.replicate u (i,false) ++ List.replicate v (j,false),?_,?_⟩
    · simp only [List.length_append,List.length_replicate]
      have := length_connector hp
      simp only [mem_range] at hu' hv
      omega
    · simp [lengthVec,add_assoc]
  have hm : area k * d + err k d ≤ cubicFactor k * d/2 := by
    have he : d^2 ≤ 2*d := by nlinarith
    unfold cubicFactor err
    linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg (4*(k:ℝ)*(2*k+1)))]
  exact to_cube (cubicFactor_pos k).le hd (front_nn _ _ _ _) (front_le _ _ _ _)
    ((CenteredTileBound.bound (rectangle k n) U V x i j hd hu).trans
      ((add_le_add (add_le_add ht le_rfl) le_rfl).trans
        ((add_right_comm _ _ _).le.trans (add_le_add hm le_rfl))))

def cubicSpread (k : ℕ) := 16 * cubicFactor k ^ 3 * overlap k

theorem cubicSpread_nn (k : ℕ) : 0 ≤ cubicSpread k := by
  have := cubicFactor_pos k
  unfold cubicSpread overlap
  positivity

theorem cubic_step (hin : ∀ x ∈ H, box (patchRadius k) (anchor k n x) ⊆ P) :
    faces V H 3 ≤ 512 * patchNoise k n U V H + cubicSpread k * faces U P 3 := by
  obtain ⟨d,hd,hcost⟩ := local_controls_at U P H (by norm_num : (0:ℝ) ≤ 2) hin
    (fun y _ i j => front_le U y i j)
  have hh := sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun j _ => sum_le_sum (s := H) fun x hx =>
      cubic_square U V (hd x hx).1 (hd x hx).2.1 (hd x hx).2.2 i j))
  have hn : (∑ _ : Axis, ∑ _ : Axis, ∑ x ∈ H, d x ^3) = 16 * ∑ x ∈ H, d x ^3 := by
    simp [Axis]; ring
  simp only [sum_add_distrib,← mul_sum,hn] at hh
  have hm := multiplicity U V H
  unfold incidences at hm
  simp only [sum_add_distrib] at hm
  unfold faces cubicSpread
  unfold faces at hcost
  linarith only [hh,hm,mul_le_mul_of_nonneg_left hcost (pow_nonneg (cubicFactor_pos k).le 3)]

end Mettapedia.QuantumTheory.YangMills.CenteredTileBound.Exchange
