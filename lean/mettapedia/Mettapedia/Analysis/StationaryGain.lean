import Mettapedia.Analysis.StationaryMetric
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Analysis.Complex.Schwarz

/-!
# Changes of a stationary quadratic form on a weighted set of coordinates

A free variation contributes X to the measured coordinates, with Y the
row map in the dual variables. H is the old Hessian in free coordinates.
Changing the metric by D in the measured coordinates adds Y D X to H.
The matrices on either side need not be adjoints, so this also works
for continuation off the real frequency slice.

The two-sided finite difference uses the changed stationary lifts at
opposite endpoints. Both gain the size of the original lift in the
measured coordinates. For a metric with a double zero, one frequency
weight can go into each lift.
-/

set_option autoImplicit false
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator

namespace Mettapedia.Analysis.StationaryMetric

section Free

variable {ι ν κ : Type*} [Fintype ι] [Fintype ν] [Fintype κ] [DecidableEq ν]
  (X : Matrix ι ν ℂ) (Y : Matrix ν ι ℂ) (H : Matrix ν ν ℂ)
  (D E : Matrix ι ι ℂ)

/-- Propagation through the new free Hessian, in the measured coordinates. -/
def through : Matrix ι ι ℂ :=
  X * (H + Y * (D * X))⁻¹ * Y

/-- The change after eliminating the free variables, with original
stationary lifts U and L on the two sides. -/
def response (U : Matrix κ ι ℂ) (L : Matrix ι κ ℂ) : Matrix κ κ ℂ :=
  U * (D * (L - through X Y H D * (D * L)))

lemma through_sub (hD : IsUnit (H + Y * (D * X))) (hE : IsUnit (H + Y * (E * X))) :
    through X Y H E - through X Y H D =
      through X Y H E * ((D-E) * through X Y H D) := by
  let A := H + Y * (D * X)
  let B := H + Y * (E * X)
  have he : B⁻¹ * B = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hE)
  have hd : A * A⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hD)
  have aux : B⁻¹ - A⁻¹ = B⁻¹ * (Y * ((D-E) * X)) * A⁻¹ := by
    have hab : Y * ((D-E) * X) = A-B := by
      unfold A B
      rw [Matrix.sub_mul, Matrix.mul_sub]
      abel
    rw [hab, Matrix.mul_sub, Matrix.sub_mul, he, Matrix.one_mul,
        Matrix.mul_assoc, hd, Matrix.mul_one]
  rw [through, through, ← Matrix.sub_mul, ← Matrix.mul_sub, aux]
  simp only [Matrix.mul_assoc, A, B]

variable (U : Matrix κ ι ℂ) (L : Matrix ι κ ℂ)

omit [Fintype κ] in
lemma response_left :
    response X Y H D U L = (U - U * (D * through X Y H D)) * (D * L) := by
  simp only [response, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]

omit [Fintype κ] in
/-- The exact secant formula holds for all nonsingular endpoints,
even if a Hessian is singular between them. -/
theorem response_sub (hD : IsUnit (H + Y * (D * X))) (hE : IsUnit (H + Y * (E * X))) :
    response X Y H D U L - response X Y H E U L =
      (U - U * (E * through X Y H E)) * ((D-E) * (L - through X Y H D * (D * L))) := by
  have he := through_sub X Y H D E hD hE
  have h := congrArg (fun M => U * (E * (M * (D * L)))) he
  simp only [response, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc] at h ⊢
  apply sub_eq_zero.mp
  convert (sub_eq_zero.mpr h) using 1
  abel

section Bounds
variable [DecidableEq ι] [DecidableEq κ]

omit [Fintype κ] in
lemma through_bound :
    ‖through X Y H D‖ ≤ ‖X‖ * ‖(H + Y * (D * X))⁻¹‖ * ‖Y‖ :=
  (l2_opNorm_mul _ Y).trans (mul_le_mul_of_nonneg_right
    (l2_opNorm_mul X _) (norm_nonneg _))

lemma response_remainder :
    ‖response X Y H D U L - U * (D * L)‖ ≤
      ‖U‖ * ‖L‖ * ‖through X Y H D‖ * ‖D‖ ^ 2 := by
  rw [response, Matrix.mul_sub, Matrix.mul_sub, sub_sub_cancel_left, norm_neg]
  refine (l2_opNorm_mul _ _).trans ?_
  refine (mul_le_mul_of_nonneg_left (l2_opNorm_mul _ _) (norm_nonneg _)).trans ?_
  apply le_trans (b := ‖U‖ * (‖D‖ * (‖through X Y H D‖ * (‖D‖ * ‖L‖))))
  · gcongr
    exact (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left
      (l2_opNorm_mul _ _) (norm_nonneg _))
  · exact le_of_eq (by ring)

theorem response_lipschitz (hD : IsUnit (H + Y * (D * X))) (hE : IsUnit (H + Y * (E * X))) :
    ‖response X Y H D U L - response X Y H E U L‖ ≤
      ‖U‖ * (1 + ‖E‖ * ‖through X Y H E‖) *
      (‖D-E‖ * ((1 + ‖through X Y H D‖ * ‖D‖) * ‖L‖)) := by
  rw [response_sub X Y H D E U L hD hE]
  apply (l2_opNorm_mul _ _).trans
  refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
  · rw [mul_add, mul_one]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl ((l2_opNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_left (l2_opNorm_mul _ _) (norm_nonneg _))))
  · apply (l2_opNorm_mul _ _).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [add_mul, one_mul, mul_assoc]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl ((l2_opNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_left (l2_opNorm_mul _ _) (norm_nonneg _))))

end Bounds

omit [Fintype κ] in
/-- The measured stationary response agrees with solving the free
equations in the full space. The observation can have a kernel. -/
theorem response_of_free {Z : Matrix ν κ ℂ}
    (hD : IsUnit (H + Y * (D * X))) (hz : H * Z + Y * (D * (L + X * Z)) = 0) :
    response X Y H D U L = U * (D * (L + X * Z)) := by
  have he : (H + Y * (D * X)) * Z = -(Y * (D * L)) := by
    rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← add_eq_zero_iff_eq_neg]
    rw [Matrix.mul_add, Matrix.mul_add, add_comm (Y * (D * L)), ← add_assoc] at hz
    exact hz
  have hh := congrArg (fun M => (H + Y * (D * X))⁻¹ * M) he
  rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp hD), Matrix.one_mul, Matrix.mul_neg] at hh
  rw [response, hh, Matrix.mul_neg, ← sub_eq_add_neg]
  simp only [through, Matrix.mul_assoc]

end Free

section Frequencies
open Finset

/-- The factor from averaging the initial point of a four-dimensional block. -/
def weight (z : Fin 4 → ℤ) : ℝ := ∏ d, (1 + |(z d : ℝ)|)⁻¹

private lemma weight_line (n : ℕ) :
    ∑ k ∈ Icc (-(n : ℤ)) n, ((1 + |(k : ℝ)|)⁻¹)^2 ≤ 3 - 2 / (n+1 : ℝ) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.cast_succ, sum_Icc_succ_eq_add_endpoints]
    simp only [Int.cast_add, Int.cast_one, Int.cast_natCast, Int.cast_neg, abs_neg,
      abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1), Nat.cast_succ]
    have h : ((1 + ((n : ℝ) + 1))⁻¹)^2 ≤ 1 / (n + 1 : ℝ) - 1 / (n + 1 + 1 : ℝ) := by
      rw [add_comm 1]
      field_simp
      linarith
    simp only [div_eq_mul_inv] at h ih ⊢
    linarith

/-- Product weights on distinct four-dimensional alias labels, without
a bound on the number of labels or a choice of tie convention. -/
theorem sum_alias_product {ζ : Type*} [Fintype ζ] (z : ζ → Fin 4 → ℤ)
    (hz : Function.Injective z) (v : ℤ → ℝ) (hv : ∀ i, 0 ≤ v i)
    {a : ℝ} (ha : ∀ n : ℕ, ∑ i ∈ Icc (-(n : ℤ)) n, v i ≤ a) :
    ∑ i, ∏ d, v (z i d) ≤ a ^ 4 := by
  classical
  let n := univ.sup fun i => univ.sup fun d => (z i d).natAbs
  let s := Icc (-(n : ℤ)) n
  have hs : univ.image z ⊆ Fintype.piFinset (fun _ : Fin 4 => s) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    apply Fintype.mem_piFinset.mpr
    intro d
    have hh : (z i d).natAbs ≤ n :=
      (le_sup (f := fun e => (z i e).natAbs) (mem_univ d)).trans (le_sup
        (f := fun j => univ.sup fun e => (z j e).natAbs) hi)
    apply mem_Icc.mpr
    omega
  let f (z : Fin 4 → ℤ) := ∏ d, v (z d)
  change (∑ i, f (z i)) ≤ _
  rw [← sum_image hz.injOn]
  apply (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => prod_nonneg fun d _ => hv (i d))).trans
  change (∑ i ∈ Fintype.piFinset (fun _ : Fin 4 => s), ∏ d, v (i d)) ≤ _
  rw [sum_prod_piFinset s (fun (_ : Fin 4) i => v i), prod_const, card_univ, Fintype.card_fin]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => hv _) (ha n) _

theorem weight_squared {ζ : Type*} [Fintype ζ] (z : ζ → Fin 4 → ℤ)
    (hz : Function.Injective z) : ∑ i, weight (z i) ^ 2 ≤ 81 := by
  simp only [weight, ← Finset.prod_pow]
  apply le_trans _ (show (3:ℝ)^4 ≤ 81 by norm_num)
  exact sum_alias_product z hz (fun i => ((1 + |(i : ℝ)|)⁻¹)^2) (fun _ => sq_nonneg _)
    (fun n => (weight_line n).trans (sub_le_self _ (by positivity)))

variable {ζ σ κ : Type*} [Fintype ζ] [Fintype σ] [Fintype κ] [DecidableEq ζ]
  [DecidableEq σ] [DecidableEq κ]

/-- One measured frequency block of a lift. -/
def piece (L : Matrix (ζ × σ) κ ℂ) (i : ζ) : Matrix σ κ ℂ :=
  L.submatrix (fun j => (i,j)) id

omit [DecidableEq ζ] [DecidableEq σ] [DecidableEq κ] [Fintype κ] in
lemma gram_sum (L : Matrix (ζ × σ) κ ℂ) :
    Lᴴ * L = ∑ i, (piece L i)ᴴ * piece L i := by
  ext j k
  rw [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  rfl

omit [DecidableEq ζ] [DecidableEq σ] in
theorem norm_stack (L : Matrix (ζ × σ) κ ℂ) (z : ζ → Fin 4 → ℤ)
    (hz : Function.Injective z) {a : ℝ} (ha : 0 ≤ a)
    (hp : ∀ i, ‖piece L i‖ ≤ a * weight (z i)) :
    ‖L‖ ≤ 9 * a := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 9*a)).mp
  rw [sq, ← l2_opNorm_conjTranspose_mul_self, gram_sum]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i, (a * weight (z i)) ^ 2 := by
      apply sum_le_sum
      intro i _
      rw [l2_opNorm_conjTranspose_mul_self, ← sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (hp i) _
    _ = a^2 * ∑ i, weight (z i) ^ 2 := by simp only [mul_pow, mul_sum]
    _ ≤ a^2 * 81 := mul_le_mul_of_nonneg_left (weight_squared z hz) (sq_nonneg _)
    _ = _ := by ring

/-- Two powers of the inverse side in a finite change of the
stationary response. The lift bounds are per alias and the inverse
bounds refer to the free Hessian at the two endpoints. -/
theorem centered_gain {ν : Type*} [Fintype ν] [DecidableEq ν]
    (X : Matrix (ζ × σ) ν ℂ) (Y : Matrix ν (ζ × σ) ℂ) (H : Matrix ν ν ℂ)
    (D E : Matrix (ζ × σ) (ζ × σ) ℂ) (U : Matrix κ (ζ × σ) ℂ) (L : Matrix (ζ × σ) κ ℂ)
    (z : ζ → Fin 4 → ℤ) (hz : Function.Injective z)
    (hD : IsUnit (H + Y * (D * X))) (hE : IsUnit (H + Y * (E * X)))
    {b a m c : ℝ} (hb : 0 < b) (ha : 0 ≤ a)
    (hU : ∀ i, ‖piece Uᴴ i‖ ≤ a/b * weight (z i))
    (hL : ∀ i, ‖piece L i‖ ≤ a/b * weight (z i))
    (hd : ‖D‖ ≤ m) (he : ‖E‖ ≤ m)
    (ht : ‖through X Y H D‖ ≤ c) (hu : ‖through X Y H E‖ ≤ c) :
    ‖response X Y H D U L - response X Y H E U L‖ ≤
      (9 * a * (1 + c*m) / b)^2 * ‖D-E‖ := by
  have hv := norm_stack Uᴴ z hz (div_nonneg ha hb.le) hU
  rw [l2_opNorm_conjTranspose] at hv
  have hw := norm_stack L z hz (div_nonneg ha hb.le) hL
  have hm := (norm_nonneg D).trans hd
  have hc := (norm_nonneg _).trans ht
  apply (response_lipschitz X Y H D E U L hD hE).trans
  apply le_trans (b := 9 * (a/b) * (1 + m*c) * (‖D-E‖ * ((1+c*m) * (9*(a/b)))))
  · gcongr
  · exact le_of_eq (by ring)

end Frequencies

open Set Metric Asymptotics Filter Topology

/-- In a convention centered on the measured faces, simultaneous
reflection reverses momentum. The equality only needs to hold near
zero. -/
theorem even_symbol {A F : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {f : A → F} {r m : ℝ} (hr : 0 < r)
    (hd : DifferentiableOn ℂ f (ball 0 r)) (h0 : f 0 = 0)
    (he : ∀ x ∈ ball (0 : A) r, f (-x) = f x)
    (hm : ∀ x ∈ ball (0 : A) r, ‖f x‖ ≤ m)
    {k : A} (hk : ‖f k‖ ≤ m) : ‖f k‖ ≤ m * (‖k‖ / r)^2 := by
  by_cases h : k ∈ ball (0 : A) r
  · have hb := ball_mem_nhds (0 : A) hr
    have hg := (hd.differentiableAt hb).hasFDerivAt
    have hf : HasFDerivAt f (fderiv ℂ f 0) (-(0 : A)) := by rwa [neg_zero]
    have hg' := hf.comp (𝕜 := ℂ) 0 (show HasFDerivAt (fun x : A => -x)
        (-ContinuousLinearMap.id ℂ A) 0 from (hasFDerivAt_id _).neg)
    have hneg : f ∘ (fun x : A => -x) =ᶠ[𝓝 0] f :=
      eventually_of_mem hb fun x hx => he x hx
    have hz : fderiv ℂ f 0 = 0 := by
      have hh := hg.unique (hg'.congr_of_eventuallyEq hneg.symm)
      ext x
      have hx := DFunLike.congr_fun hh x
      change fderiv ℂ f 0 x = fderiv ℂ f 0 (-x) at hx
      rw [map_neg] at hx
      apply (smul_eq_zero.mp (show (2 : ℂ) • (fderiv ℂ f 0 x) = 0 from ?_)).resolve_left (by norm_num)
      rw [two_smul, ← eq_neg_iff_add_eq_zero]
      exact hx
    rw [hz] at hg
    have hsmall : (f · - f 0) =o[𝓝 0] (fun w => ‖w - (0 : A)‖ ^ 1) := by
      simpa using hg.isLittleO.norm_right
    have hm' : MapsTo f (ball 0 r) (closedBall (f 0) m) := by
      intro x hx
      simpa [mem_closedBall, h0] using hm x hx
    simpa [h0] using Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO hd hm' hsmall h
  · have hh : 1 ≤ ‖k‖ / r := (one_le_div hr).mpr (by simpa [mem_ball] using h)
    exact hk.trans (le_mul_of_one_le_right ((norm_nonneg _).trans hk)
      (one_le_pow₀ hh))

variable {ζ σ : Type*} [Fintype ζ] [Fintype σ] [DecidableEq ζ] [DecidableEq σ]

/-- Diagonal blocks with frequency as the first index. -/
def blocks (D : ζ → Matrix σ σ ℂ) : Matrix (ζ × σ) (ζ × σ) ℂ :=
  Matrix.of fun i j => if i.1 = j.1 then D i.1 i.2 j.2 else 0

lemma blocks_norm (D : ζ → Matrix σ σ ℂ) {m : ℝ} (hm : 0 ≤ m)
    (hd : ∀ i, ‖D i‖ ≤ m) :
    ‖blocks D‖ ≤ m := by
  rw [← l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ hm
  intro x
  let v (i : ζ) := EuclideanSpace.equiv σ ℂ |>.symm (fun j => x (i,j))
  have he (i : ζ) (j : σ) : toEuclideanCLM (𝕜 := ℂ) (n := ζ × σ) (blocks D) x (i,j) =
      toEuclideanCLM (𝕜 := ℂ) (n := σ) (D i) (v i) j := by
    rw [ofLp_toEuclideanCLM, ofLp_toEuclideanCLM, mulVec, dotProduct, Fintype.sum_prod_type]
    simp [blocks, ite_mul, mulVec, dotProduct, v]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ m * ‖x‖)).mp
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, mul_pow, EuclideanSpace.norm_sq_eq,
    Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have h : ‖toEuclideanCLM (𝕜 := ℂ) (n := σ) (D i) (v i)‖ ≤ m * ‖v i‖ := by
    refine ((toEuclideanCLM (𝕜 := ℂ) (n := σ) (D i)).le_opNorm _).trans (mul_le_mul_of_nonneg_right ?_
      (norm_nonneg _))
    rw [l2_opNorm_toEuclideanCLM]
    exact hd i
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq] at hsq
  simp only [he]
  exact hsq

/-- Each of the two measured lifts absorbs one factor t, leaving
a bounded multiplier. Its norm is independent of the number of aliases. -/
theorem weighted_symbol {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    {f : A → Matrix σ σ ℂ} {r m c : ℝ} (hr : 0 < r) (hm : 0 ≤ m)
    (hd : DifferentiableOn ℂ f (ball 0 r)) (h0 : f 0 = 0)
    (he : ∀ x ∈ ball (0 : A) r, f (-x) = f x)
    (hf : ∀ x ∈ ball (0 : A) r, ‖f x‖ ≤ m)
    (k : ζ → A) (t : ζ → ℝ) (ht : ∀ i, 0 < t i)
    (hk : ∀ i, ‖f (k i)‖ ≤ m) (hw : ∀ i, ‖k i‖ ≤ c * t i) :
    ‖blocks (fun i => ((t i)^2)⁻¹ • f (k i))‖ ≤ m * (c/r)^2 := by
  apply blocks_norm _ (by positivity)
  intro i
  have hh := even_symbol hr hd h0 he hf (hk i)
  rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by exact pow_pos (ht i) 2)]
  apply hh.trans
  rw [show t i ^ 2 * (m * (c / r) ^ 2) = m * (c * t i / r)^2 by ring]
  gcongr
  exact hw i

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]

/-- Metric change in coordinates weighted by t on each leg. -/
def scaled (k : ζ → A) (t : ζ → ℝ) (f : A → Matrix σ σ ℂ) :=
  blocks fun i => ((t i)^2)⁻¹ • f (k i)

omit [Fintype ζ] [Fintype σ] [DecidableEq σ] [NormedAddCommGroup A] [NormedSpace ℂ A] in
lemma scaled_sub (k : ζ → A) (t : ζ → ℝ) (f g : A → Matrix σ σ ℂ) :
    scaled k t f - scaled k t g = scaled k t (f-g) := by
  ext i j
  simp only [scaled, blocks, Matrix.sub_apply, Matrix.of_apply, Pi.sub_apply, smul_sub]
  split <;> simp

/-- On a centered analytic symbol, the Lipschitz bound decays as the
inverse square of the block side. The bound δ for the symbol difference is
needed only on a fixed ball around zero and on the sampled aliases. -/
theorem analytic_gain {ν κ : Type*} [Fintype ν] [DecidableEq ν] [Fintype κ] [DecidableEq κ]
    (X : Matrix (ζ × σ) ν ℂ) (Y : Matrix ν (ζ × σ) ℂ) (H : Matrix ν ν ℂ)
    (U : Matrix κ (ζ × σ) ℂ) (L : Matrix (ζ × σ) κ ℂ)
    (z : ζ → Fin 4 → ℤ) (hz : Function.Injective z)
    (k : ζ → A) (t : ζ → ℝ) (ht : ∀ i, 0 < t i)
    {b a r m δ c w : ℝ} (hb : 0 < b) (ha : 0 ≤ a) (hr : 0 < r)
    (hm : 0 ≤ m) (hδ : 0 ≤ δ) (hw : ∀ i, ‖k i‖ ≤ w * t i)
    (hU : ∀ i, ‖piece Uᴴ i‖ ≤ a/b * weight (z i))
    (hL : ∀ i, ‖piece L i‖ ≤ a/b * weight (z i))
    (f g : A → Matrix σ σ ℂ)
    (hf : DifferentiableOn ℂ f (ball 0 r)) (hg : DifferentiableOn ℂ g (ball 0 r))
    (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (hp : ∀ x ∈ ball (0 : A) r, f (-x) = f x ∧ g (-x) = g x)
    (hfg : ∀ x ∈ ball (0 : A) r ∪ range k, ‖f x‖ ≤ m ∧ ‖g x‖ ≤ m ∧ ‖f x - g x‖ ≤ δ)
    (hi : IsUnit (H + Y * (scaled k t f * X))) (hj : IsUnit (H + Y * (scaled k t g * X)))
    (hs : ‖through X Y H (scaled k t f)‖ ≤ c) (hu : ‖through X Y H (scaled k t g)‖ ≤ c) :
    ‖response X Y H (scaled k t f) U L - response X Y H (scaled k t g) U L‖ ≤
      (9 * a * (1 + c * (m * (w/r)^2)) * (w/r) / b)^2 * δ := by
  have ha₁ := weighted_symbol hr hm hf hf0 (fun x hx => (hp x hx).1)
    (fun x hx => (hfg x (.inl hx)).1) k t ht (fun i => (hfg _ (.inr ⟨i,rfl⟩)).1) hw
  have ha₂ := weighted_symbol hr hm hg hg0 (fun x hx => (hp x hx).2)
    (fun x hx => (hfg x (.inl hx)).2.1) k t ht (fun i => (hfg _ (.inr ⟨i,rfl⟩)).2.1) hw
  have hab : ‖scaled k t f - scaled k t g‖ ≤ δ * (w/r)^2 := by
    rw [scaled_sub]
    apply weighted_symbol hr hδ (hf.sub hg) (by simp [hf0, hg0]) _ _ k t ht _ hw
    · exact fun x hx => by simp [(hp x hx).1, (hp x hx).2]
    · exact fun x hx => (hfg x (.inl hx)).2.2
    · exact fun i => (hfg _ (.inr ⟨i,rfl⟩)).2.2
  apply (centered_gain X Y H _ _ U L z hz hi hj hb ha hU hL ha₁ ha₂ hs hu).trans
  apply (mul_le_mul_of_nonneg_left hab (sq_nonneg _)).trans
  exact le_of_eq (by ring)

end Mettapedia.Analysis.StationaryMetric
