import Mettapedia.QuantumTheory.YangMills.CenteredTileLoss

/-!
# Signed response about the straight crossings

In the two ordered paths of a square expand each link about its straight
crossing. Keep the term linear in the difference between the retained
field and the path mean. The cross terms with the reference crossing
are needed for pairing the two squares bordering an edge.
-/

set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical Quaternion RealInnerProductSpace BigOperators

namespace Mettapedia.QuantumTheory.YangMills.CenteredTileBound.Exchange

open CenteredConnectors CenteredWords SU2CenteredBlock
open SU2WilsonBlockPilot (SU2)
open SU2WilsonCoordinates (quaternion quaternion_mul norm_quaternion)
open SU2WilsonForwardNoise (square_nonneg)
open Mettapedia.Combinatorics.PolymerGas.CoverBox (box)
open WilsonPathDispersion (Letter)

section TwoPaths
variable {I : Type*} {s : Finset I}

def remainder (s : Finset I) (a b : I → SU2) (u v w z : SU2) :=
  quaternion (u*v) - (𝔼 i ∈ s, quaternion (a i*b i)) -
    ((quaternion u-mid s a)*quaternion z + quaternion w*(quaternion v-mid s b))

def spread (s : Finset I) (a : I → SU2) (w : SU2) := 𝔼 i ∈ s, gap (a i) w ^ 2

theorem spread_nn (s : Finset I) (a : I → SU2) (w : SU2) : 0 ≤ spread s a w :=
  expect_nonneg fun _ _ => sq_nonneg _

theorem pair_remainder (hs : s.Nonempty) (a b : I → SU2) (u v w z : SU2) :
    ‖remainder s a b u v w z‖ ≤
      ‖quaternion u-mid s a‖^2 + ‖quaternion v-mid s b‖^2 +
      (spread s a w + spread s b z)/2 := by
  let X := quaternion u-mid s a
  let Y := quaternion v-mid s b
  let C := (𝔼 i ∈ s, quaternion (a i)*quaternion (b i))-mid s a*mid s b
  have he : remainder s a b u v w z =
      X*Y + X*(mid s b-quaternion z) + (mid s a-quaternion w)*Y - C := by
    unfold X Y C remainder
    simp only [quaternion_mul]
    noncomm_ring
  rw [he,spread,spread]
  simp only [gap,fluctuation hs]
  refine (norm_sub_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) (covariance hs a b)).trans ?_)
  rw [norm_mul,norm_mul,norm_mul]
  unfold X Y
  nlinarith only [sq_nonneg (‖quaternion u-mid s a‖ - ‖quaternion v-mid s b‖),
    sq_nonneg (‖quaternion u-mid s a‖ - ‖mid s b-quaternion z‖),
    sq_nonneg (‖quaternion v-mid s b‖ - ‖mid s a-quaternion w‖)]

theorem defect (hs : s.Nonempty) (a : I → SU2) (u w : SU2) :
    ‖quaternion u-mid s a‖^2 ≤ SU2WilsonForwardNoise.square (mid s a) u + spread s a w ^ 2 ∧
    ‖quaternion u-mid s a‖^2 ≤ SU2WilsonForwardNoise.square (mid s a) u + spread s a w := by
  have hh : 1-‖mid s a‖ ≤ spread s a w := by
    rw [spread]
    simp only [gap,fluctuation hs]
    nlinarith [norm_nonneg (mid s a),norm_mid hs a,sq_nonneg ‖mid s a-quaternion w‖]
  have hu : 0 ≤ 1-‖mid s a‖ := sub_nonneg.mpr (norm_mid hs a)
  rw [norm_sub_sq_real,norm_quaternion,SU2WilsonForwardNoise.square,SU2WilsonAveragedKernel.pairing]
  constructor
  · nlinarith only [pow_le_pow_left₀ hu hh 2]
  · nlinarith only [hh,mul_nonneg hu (norm_nonneg (mid s a))]

end TwoPaths

variable {k : ℕ} {n : Axis → ℕ}

def transfer (k : ℕ) (n : Axis → ℕ) (U : Field (Box (dilate k n)) SU2)
    (x : Box n) (i : Axis) :=
  line (unit _) U (anchor k n x) (i,false) (2*k+1)

def pathAt (k : ℕ) (n : Axis → ℕ) (U : Field (Box (dilate k n)) SU2)
    (x : Box n) (i : Axis) :=
  path (unit _) k U (anchor k n x) (i,false)

def increment (k : ℕ) (n : Axis → ℕ) (U : Field (Box (dilate k n)) SU2)
    (V : Field (Box n) SU2) (x : Box n) (i : Axis) :=
  quaternion (V (x,i)) - mid (paths k) (pathAt k n U x i)

def dispersion (k : ℕ) (n : Axis → ℕ) (U : Field (Box (dilate k n)) SU2)
    (x : Box n) (i : Axis) :=
  spread (paths k) (pathAt k n U x i) (transfer k n U x i)

def linear (k : ℕ) (n : Axis → ℕ) (U : Field (Box (dilate k n)) SU2)
    (V : Field (Box n) SU2) (x : Box n) (i j : Axis) :=
  increment k n U V x i * quaternion (transfer k n U (x+unit n i) j) +
    quaternion (transfer k n U x i) * increment k n U V (x+unit n i) j

def rest (k : ℕ) (n : Axis → ℕ) (U : Field (Box (dilate k n)) SU2)
    (V : Field (Box n) SU2) (x : Box n) (i j : Axis) :=
  remainder (paths k) (pathAt k n U x i) (pathAt k n U (x+unit n i) j)
    (V (x,i)) (V (x+unit n i,j)) (transfer k n U x i) (transfer k n U (x+unit n i) j)

variable (U : Field (Box (dilate k n)) SU2) (V : Field (Box n) SU2)

theorem identity (x : Box n) (i j : Axis) :
    square (unit n) V x (i,false) (j,false) - joint k n U x i j =
      linear k n U V x i j - linear k n U V x j i + (rest k n U V x i j - rest k n U V x j i) := by
  have he (i) : anchor k n (x+unit n i) =
      anchor k n x + vector (unit _) k (i,false) := (rectangle k n).step x i
  simp only [square,difference,joint,across,CenteredWords.read,delta,rest,remainder,
    linear,increment,pathAt,he,Bool.false_eq_true,↓reduceIte,expect_sub_distrib]
  abel

theorem inc (x : Box n) (i : Axis) :
    ‖increment k n U V x i‖^2 ≤
        noise (rectangle k n) U V x i ^2 + dispersion k n U x i ^2 ∧
    ‖increment k n U V x i‖^2 ≤
        noise (rectangle k n) U V x i ^2 + dispersion k n U x i := by
  have hh := defect (paths_available k) (pathAt k n U x i) (V (x,i)) (transfer k n U x i)
  rw [noise,Real.sq_sqrt (square_nonneg _ _)]
  rw [pathAt,mid_path] at hh
  unfold increment dispersion pathAt
  rw [mid_path]
  exact hh

def localNoise (k : ℕ) (n : Axis → ℕ) (U : Field (Box (dilate k n)) SU2)
    (V : Field (Box n) SU2) (x : Box n) (i j : Axis) :=
  noise (rectangle k n) U V x i ^2 + noise (rectangle k n) U V (x+unit n i) j ^2

def localSpread (k : ℕ) (n : Axis → ℕ) (U : Field (Box (dilate k n)) SU2)
    (x : Box n) (i j : Axis) :=
  dispersion k n U x i + dispersion k n U (x+unit n i) j

theorem rest_bound (x : Box n) (i j : Axis) :
    ‖rest k n U V x i j‖ ≤ localNoise k n U V x i j + 3/2 * localSpread k n U x i j := by
  refine (pair_remainder (paths_available k) _ _ _ _ _ _).trans ?_
  have hi := (inc U V x i).2
  have hj := (inc U V (x+unit n i) j).2
  unfold increment at hi hj
  unfold localNoise localSpread dispersion at *
  linarith

private theorem inner_left {u : ℍ} (hu : ‖u‖ = 1) (a b : ℍ) :
    ⟪u*a,u*b⟫ = ⟪a,b⟫ := by
  have he := norm_sub_sq_real (u*a) (u*b)
  rw [← mul_sub,norm_mul,norm_mul,norm_mul,hu,one_mul,norm_sub_sq_real] at he
  linarith

private theorem inner_right {v : ℍ} (hv : ‖v‖ = 1) (a b : ℍ) :
    ⟪a*v,b*v⟫ = ⟪a,b⟫ := by
  have he := norm_sub_sq_real (a*v) (b*v)
  rw [← sub_mul,norm_mul,norm_mul,norm_mul,hv,mul_one,norm_sub_sq_real] at he
  linarith

private theorem pair {z z' u v : ℍ} (X : ℍ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    {C D : ℝ} (hc : 0 < C) (h : ‖z*v-u*z'‖^2 ≤ 2*C*D) :
    2*⟪z',X*v⟫ - 2*⟪z,u*X⟫ ≤ D/8 + 16*C*‖X‖^2 := by
  have he : ⟪z',X*v⟫ - ⟪z,u*X⟫ = ⟪u*z'-z*v,u*X*v⟫ := by
    rw [inner_sub_left,inner_right hv,mul_assoc u X,inner_left hu]
  rw [← mul_sub, he]
  have hi := real_inner_le_norm (u*z'-z*v) (u*X*v)
  rw [norm_mul,norm_mul,hu,hv,one_mul,mul_one,norm_sub_rev] at hi
  apply le_of_mul_le_mul_left _ (show 0 < 16*C by positivity)
  nlinarith only [h, mul_le_mul_of_nonneg_left hi hc.le,
    sq_nonneg (‖z*v-u*z'‖-16*C*‖X‖)]

variable (P : Finset (Box (dilate k n))) (H : Finset (Box n))

def charge (k : ℕ) (n : Axis → ℕ) (U : Field (Box (dilate k n)) SU2)
    (V : Field (Box n) SU2) (H : Finset (Box n)) (x : Box n) (i j : Axis) :=
  if x ∈ H then ‖increment k n U V x i‖^2 + ‖increment k n U V (x+unit n i) j‖^2 else 0

theorem charge_nn (x : Box n) (i j : Axis) : 0 ≤ charge k n U V H x i j := by
  rw [charge]
  split <;> positivity

def bill (k : ℕ) (n : Axis → ℕ) (U : Field (Box (dilate k n)) SU2)
    (V : Field (Box n) SU2) (x : Box n) (i j : Axis) :=
  32 * coefficient k * (‖increment k n U V x i‖^2 + ‖increment k n U V (x+unit n i) j‖^2) +
    2 * front V x i j * ‖rest k n U V x i j‖

/-- Changes of the signed square that preserve the straight-edge comparison.
The field at each end of an edge can be in a different frame. -/
structure SquareTest where
  read : ℍ → ℍ
  zero : read 0 = 0
  swap : ∀ z, read (-z) = -read z
  frames : ∀ {u v : ℍ}, ‖u‖ = 1 → ‖v‖ = 1 → ∀ z y,
    ‖read z * v - u * read y‖ ≤ ‖z * v - u * y‖

variable [∀ i, NeZero (n i)]

namespace SquareTest

def plain : SquareTest := ⟨id,rfl,fun _ => rfl,fun _ _ _ _ => le_rfl⟩

theorem norm_le (T : SquareTest) (z : ℍ) : ‖T.read z‖ ≤ ‖z‖ := by
  simpa [T.zero] using T.frames (u := 1) (v := 1) norm_one norm_one z 0

def pairing (T : SquareTest) (k : ℕ) (n : Axis → ℕ) (U : Field (Box (dilate k n)) SU2)
    (V : Field (Box n) SU2) (H : Finset (Box n)) (x : Box n) (i j : Axis) :=
  2*⟪T.read (observed V H x i j),square (unit n) V x (i,false) (j,false)-joint k n U x i j⟫

def edgeTerm (T : SquareTest) (k : ℕ) (n : Axis → ℕ) (U : Field (Box (dilate k n)) SU2)
    (V : Field (Box n) SU2) (H : Finset (Box n)) (x : Box n) (i j : Axis) :=
  let y := x + unit n j
  2*⟪T.read (observed V H y i j),increment k n U V y i * quaternion (transfer k n U (y+unit n i) j)⟫ -
  2*⟪T.read (observed V H x i j),quaternion (transfer k n U x j) * increment k n U V y i⟫

omit [∀ i, NeZero (n i)] in
theorem edge_estimate (T : SquareTest) (hk : 1 ≤ k) (x : Box n) (i j : Axis) :
    let y := x + unit n j
    edgeTerm T k n U V H x i j ≤
      (loss k n U V P H x i j + loss k n U V P H y i j)/8 +
      16 * coefficient k * (charge k n U V H y i j + charge k n U V H x j i) := by
  let y := x + unit n j
  have hc := coefficient_pos k
  by_cases hh : x ∈ H ∨ y ∈ H
  · have hm : ‖increment k n U V y i‖^2 ≤ charge k n U V H y i j + charge k n U V H x j i := by
      rcases hh with h|h
      · refine le_trans ?_ (le_add_of_nonneg_left (charge_nn U V H y i j))
        rw [charge,ite_eq_left h]
        exact le_add_of_nonneg_left (sq_nonneg _)
      · refine le_trans ?_ (le_add_of_nonneg_right (charge_nn U V H x j i))
        rw [charge,ite_eq_left h]
        exact le_add_of_nonneg_right (sq_nonneg _)
    have he := compare_straight (unit _) U P (anchor k n x) (i,false) j hk
      (observed V H x i j) (observed V H y i j)
    have hs (x : Box n) (i : Axis) : anchor k n (x+unit n i) =
        anchor k n x + vector (unit _) k (i,false) := (rectangle k n).step _ _
    dsimp only at he
    rw [← hs x j, ← hs (x+unit n j) i] at he
    exact (pair (increment k n U V y i) (norm_straight _ _ _ _ _) (norm_straight _ _ _ _ _)
      hc ((pow_le_pow_left₀ (norm_nonneg _) (T.frames (norm_straight _ _ _ _ _)
        (norm_straight _ _ _ _ _) _ _) 2).trans he)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hm (by positivity)))
  · push Not at hh
    dsimp only [edgeTerm]
    have hy : x+unit n j ∉ H := hh.2
    simp only [observed,ite_eq_right hh.1,ite_eq_right hy,T.zero,inner_zero_left,mul_zero,sub_zero]
    exact add_nonneg (div_nonneg (add_nonneg (debit_nn _ _ _) (debit_nn _ _ _)) (by norm_num))
      (mul_nonneg (by positivity) (add_nonneg (charge_nn _ _ _ _ _ _) (charge_nn _ _ _ _ _ _)))

theorem edge_sum (T : SquareTest) (hk : 1 ≤ k) (i j : Axis) :
    ∑ x, edgeTerm T k n U V H x i j ≤
      (∑ x, loss k n U V P H x i j)/4 +
      16 * coefficient k * (∑ x, (charge k n U V H x i j + charge k n U V H x j i)) := by
  have he := sum_le_sum (s := univ) (fun x _ => edge_estimate U V P H T hk x i j)
  have ht (f : Box n → ℝ) : ∑ x, f (x+unit n j) = ∑ x, f x := Equiv.sum_comp
    (Equiv.addRight (unit n j)) f
  simp only [sum_add_distrib,← sum_div,← mul_sum,
    ht (fun x => loss k n U V P H x i j),ht (fun x => charge k n U V H x i j)] at he
  rw [sum_add_distrib]
  linarith

theorem linear_eq (T : SquareTest) (i j : Axis) :
    ∑ x, 2 * ⟪T.read (observed V H x i j),linear k n U V x i j - linear k n U V x j i⟫ =
      (∑ x, edgeTerm T k n U V H x i j) + ∑ x, edgeTerm T k n U V H x j i := by
  let f (i j : Axis) (y : Box n) :=
    2*⟪T.read (observed V H y i j), increment k n U V y i * quaternion (transfer k n U (y+unit n i) j)⟫
  let g (i j : Axis) (x : Box n) :=
    2*⟪T.read (observed V H x i j),quaternion (transfer k n U x j)*increment k n U V (x+unit n j) i⟫
  have he (i j : Axis) : ∑ x, edgeTerm T k n U V H x i j = (∑ x, f i j x) - ∑ x, g i j x := by
    change (∑ x, (f i j (x+unit n j) - g i j x)) = _
    rw [sum_sub_distrib]
    exact congrArg (fun z : ℝ => z - ∑ x, g i j x) (Equiv.sum_comp (Equiv.addRight (unit n j)) (f i j))
  rw [he,he,← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  dsimp only [f,g,linear]
  rw [observed_swap _ _ _ i j]
  simp only [inner_sub_right,inner_add_right,T.swap,inner_neg_left]
  ring

/-- Only links bounding the selected faces are charged, even when the
test vanishes on one of the two faces adjacent to the edge. -/
theorem signed (T : SquareTest) (hk : 1 ≤ k)
    (hin : ∀ x ∈ H, box (patchRadius k) (anchor k n x) ⊆ P) (i j : Axis) :
    ∑ x, 2 * ⟪T.read (observed V H x i j),linear k n U V x i j - linear k n U V x j i⟫ ≤
      (∑ x, loss k n U V P H x i j)/2 +
      32 * coefficient k * (∑ x, (charge k n U V H x i j + charge k n U V H x j i)) := by
  rw [linear_eq]
  have hi := edge_sum U V P H T hk i j
  have hj := edge_sum U V P H T hk j i
  rw [sum_swap _ _ _ _ hin i j] at hj
  simp only [sum_add_distrib] at hi hj ⊢
  linarith only [hi,hj]

omit [∀ i, NeZero (n i)] in
theorem bill_local (T : SquareTest) (x : Box n) (i j : Axis) :
    32 * coefficient k * (charge k n U V H x i j + charge k n U V H x j i) +
        pairing T k n U V H x i j ≤
      2 * ⟪T.read (observed V H x i j),linear k n U V x i j - linear k n U V x j i⟫ +
      (if x ∈ H then bill k n U V x i j + bill k n U V x j i else 0) := by
  rw [pairing,identity,inner_add_right]
  by_cases hx : x ∈ H
  · have hh := (real_inner_le_norm (T.read (observed V H x i j))
      (rest k n U V x i j - rest k n U V x j i)).trans
        (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _))
    have hm := T.norm_le (observed V H x i j)
    rw [observed_norm,ite_eq_left hx] at hm
    replace hh := hh.trans (mul_le_mul_of_nonneg_right hm (by positivity))
    simp only [charge,bill,ite_eq_left hx,front_swap V x i j]
    linarith only [hh]
  · simp [hx,charge,observed,T.zero]

theorem pairing_bound (T : SquareTest) (hk : 1 ≤ k)
    (hin : ∀ x ∈ H, box (patchRadius k) (anchor k n x) ⊆ P) (i j : Axis) :
    (∑ x, pairing T k n U V H x i j) ≤ (∑ x, loss k n U V P H x i j)/2 +
      ∑ x ∈ H, (bill k n U V x i j + bill k n U V x j i) := by
  have he := sum_le_sum (s := univ) (fun x _ => bill_local U V H T x i j)
  rw [sum_add_distrib,sum_add_distrib (f := fun x => 2 * ⟪T.read (observed V H x i j),
    linear k n U V x i j - linear k n U V x j i⟫),← mul_sum,← sum_filter,
    filter_mem_eq_inter,univ_inter] at he
  linarith only [he,signed U V P H T hk hin i j]

end SquareTest

theorem balance (hk : 1 ≤ k)
    (hin : ∀ x ∈ H, box (patchRadius k) (anchor k n x) ⊆ P) (i j : Axis) :
    (∑ x ∈ H, (front V x i j)^2) + (∑ x, loss k n U V P H x i j)/2 ≤
      (∑ y ∈ P, (front U y i j)^2) + ∑ x ∈ H, (bill k n U V x i j + bill k n U V x j i) := by
  have ht := SquareTest.pairing_bound U V P H SquareTest.plain hk hin i j
  change (∑ x, differenceTerm k n U V H x i j) ≤ _ at ht
  linarith only [ht,global_eq U V P H hin i j]

end Mettapedia.QuantumTheory.YangMills.CenteredTileBound.Exchange
