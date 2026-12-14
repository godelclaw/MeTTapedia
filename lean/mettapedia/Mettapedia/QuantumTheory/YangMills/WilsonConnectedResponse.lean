import Mettapedia.QuantumTheory.YangMills.WilsonRadialResponse

/-!
# Connected changes of generated Wilson plaquette terms

Finite differences of the log integral use a common normalized posterior.
A retained correction can be recombined before any of the differences.
The pair estimate below uses a squared sum of the correlations. It keeps
the linear term in the correlation caused by moving means.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Finset MeasureTheory
open scoped Classical
namespace Mettapedia.QuantumTheory.YangMills.WilsonConnectedResponse

open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonBlockPilot
open SU2WilsonAveragedBlock SU2WilsonAveragedKernel SU2WilsonAveragedFixedRoot
open SU2WilsonAveragedFiniteEnergy WilsonSignedPatch WilsonRadialResponse
open WilsonBlockElimination (expectation)

variable {ι : Type*}

/-- The coefficient of a set of tags in the finite change of the action. -/
def connected (L : Finset ι → ℝ) (S : Finset ι) : ℝ :=
  ∑ A ∈ S.powerset, (-1 : ℝ) ^ (S.card - A.card) * L A

lemma connected_insert [DecidableEq ι] (L : Finset ι → ℝ) {S : Finset ι} {i : ι} (hi : i ∉ S) :
    connected L (insert i S) =
      connected (fun A => L (insert i A) - L A) S := by
  unfold connected
  rw [sum_powerset_insert hi, ← sum_add_distrib, card_insert_of_notMem hi]
  refine sum_congr rfl fun A hA => ?_
  have hs := mem_powerset.mp hA
  have hc := card_le_card hs
  rw [card_insert_of_notMem (notMem_mono hs hi), Nat.add_sub_add_right,
    show S.card + 1 - A.card = S.card - A.card + 1 by omega, pow_succ]
  ring

theorem reassemble (S : Finset ι) (L : Finset ι → ℝ) :
    ∑ A ∈ S.powerset, connected L A = L S := by
  induction S using Finset.induction_on generalizing L with
  | empty => simp [connected]
  | @insert i S hi ih =>
    rw [sum_powerset_insert hi, ih]
    have he : ∑ A ∈ S.powerset, connected L (insert i A) =
        ∑ A ∈ S.powerset, connected (fun T => L (insert i T) - L T) A :=
      sum_congr rfl fun _ h => connected_insert L (notMem_mono (mem_powerset.mp h) hi)
    rw [he, ih]
    ring

variable {n : ℕ}

/-- A simultaneous change at one interpolation parameter, before averaging. -/
def multiplier (β z : ℝ) (F : Face n → C(ℝ, ℝ)) (S : Finset (Face n)) :
    C(Field (doubleIndex n), ℝ) where
  toFun U := Real.exp (z * ∑ p ∈ S, F p (coordinate β p U))
  continuous_toFun := by fun_prop

def partition (β z : ℝ) (V : Field n) (F : Face n → C(ℝ, ℝ)) (S : Finset (Face n)) :=
  expectation volume (posterior β V) (multiplier β z F S)

theorem partition_eq (β z : ℝ) (V : Field n) (F : Face n → C(ℝ, ℝ)) (S : Finset (Face n)) :
    let W := coupledDensity (doubleIndex n) 4 β
    partition β z V F S =
      coarseDensity n (4*β) (W * multiplier β z F S) V / coarseDensity n (4*β) W V := by
  intro W
  apply congrArg (· / coarseDensity n (4*β) W V)
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro U
  change W U * density n (4*β) (V,U) * multiplier β z F S U =
    W U * multiplier β z F S U * density n (4*β) (V,U)
  ring

theorem partition_pos (β z : ℝ) (V : Field n) (F : Face n → C(ℝ, ℝ)) (S : Finset (Face n)) :
    0 < partition β z V F S := by
  rw [partition_eq]
  have hw : ∀ U, 0 < coupledDensity (doubleIndex n) 4 β U :=
    coarseDensity_pos _ _ _ (wilsonDensity_pos _ β)
  exact div_pos (coarseDensity_pos _ _ _ (fun U => mul_pos (hw U) (Real.exp_pos _)) V)
    (coarseDensity_pos _ _ _ hw V)

/-- Both terms are placed inside the same normalized Haar integral.
The decomposition may depend on the face and the coupling. -/
theorem recombine (β z : ℝ) (V : Field n) (a Q P : Face n → C(ℝ, ℝ))
    (S : Finset (Face n)) :
    let W := coupledDensity (doubleIndex n) 4 β
    ∑ A ∈ S.powerset,
      connected (fun T => -Real.log (partition β z V ((a-Q)+(Q-P)) T)) A =
      -Real.log (coarseDensity n (4*β) (W * multiplier β z (a-P) S) V /
        coarseDensity n (4*β) W V) := by
  intro W
  rw [reassemble, sub_add_sub_cancel, partition_eq]

lemma partition_singleton (β z : ℝ) (V : Field n) (F : Face n → C(ℝ, ℝ)) (p : Face n) :
    partition β z V F {p} = ∫ x, Real.exp (z * F p x) ∂radial β p V := by
  change expectation volume (posterior β V) (multiplier β z F {p}) = _
  have he : multiplier β z F {p} = faceTag p (scaled β (factor (F p) z)) := by
    ext U
    simp [multiplier,faceTag,scaled,factor,coordinate]
  rw [he]
  exact (radial_mean β p V (factor (F p) z)).symm

theorem connected_pair (β z : ℝ) (V : Field n) (F : Face n → C(ℝ, ℝ))
    {p q : Face n} (hp : p ≠ q) :
    connected (fun T => -Real.log (partition β z V F T)) {p,q} =
    -Real.log (partition β z V F {p,q} /
      (partition β z V F {p} * partition β z V F {q})) := by
  have h := partition_pos β z V F
  have h0 : partition β z V F ∅ = 1 := by
    rw [partition_eq]
    have he : multiplier β z F ∅ = 1 := by ext; simp [multiplier]
    rw [he, mul_one, div_self]
    exact (coarseDensity_pos _ _ _ (coarseDensity_pos _ _ _ (wilsonDensity_pos _ β)) V).ne'
  rw [connected_insert _ (show p ∉ ({q} : Finset (Face n)) by simpa using hp),
    Real.log_div (h _).ne' (mul_pos (h _) (h _)).ne', Real.log_mul (h _).ne' (h _).ne']
  have hq : ({q} : Finset (Face n)) = insert q ∅ := rfl
  rw [hq, connected_insert _ (notMem_empty q)]
  simp [connected,h0]
  ring

section Residual

open scoped InnerProductSpace

/-- A posteriori test of a proposed minimizer of a least-squares problem.
The residual is tested only on free coordinates. The two maps T and U
read the free tree variables at the two different scales. -/
theorem curl_error {E G H A B : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    (L : E →ₗ[ℝ] G) (D : E →ₗ[ℝ] H) (T : E →ₗ[ℝ] A) (U : E →ₗ[ℝ] B)
    (x y : E) (f : G) (r : A) (s : B)
    (hx : ∀ z, ⟪L x - f, L z⟫_ℝ = 0)
    (hy : ∀ z, ⟪L y - f, L z⟫_ℝ = ⟪r,T z⟫_ℝ + ⟪s,U z⟫_ℝ)
    (ht : ∀ z, ‖T z‖ ≤ 240 * ‖L z‖) (hu : ∀ z, ‖U z‖ ≤ 70 * ‖L z‖)
    (hd : ∀ z, ‖D z‖ ≤ 9/4 * ‖L z‖)
    (hr : ‖r‖ ≤ 36 * (63/10^8)) (hs : ‖s‖ ≤ 36 * (2/10^8)) :
    ‖D y - D x‖ ≤ 13/1000 := by
  let z := y - x
  have he : ‖L z‖^2 = ⟪r,T z⟫_ℝ + ⟪s,U z⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, ← hy, ← sub_zero ⟪L y - f,L z⟫_ℝ,
      ← hx z, ← inner_sub_left, sub_sub_sub_cancel_right]
    change ⟪L (y-x), L z⟫_ℝ = _
    rw [map_sub]
  have h₁ := (real_inner_le_norm r (T z)).trans (mul_le_mul hr (ht z)
    (norm_nonneg _) (by norm_num))
  have h₂ := (real_inner_le_norm s (U z)).trans (mul_le_mul hs (hu z)
    (norm_nonneg _) (by norm_num))
  have hl : ‖L z‖ ≤ 36 * (63*240+2*70)/10^8 := by
    by_contra! h
    linarith only [he,h₁,h₂,mul_pos (sub_pos.mpr h)
      (show 0 < ‖L z‖ by linarith only [h])]
  rw [← map_sub]
  exact (hd z).trans (by linarith only [hl])

end Residual

section Pair

/-- Two contributions to the fourth derivative of a connected pair.
The correlation is set to zero on the diagonal, since a set has no repeated tags. -/
def pairFourth (a b r : ℝ) : ℝ :=
  16 * r * a * b * (a^2 + b^2) + 240 * r^2 * (a^2 + b^2)^2

def share (a b u v R : ℝ) : ℝ :=
  488 * R^2 * (u * a^4) + 8 * (u * a^2) * (v * b^2)

/-- The three candidate trees bound the cost by either choice of center.
Only a square sum of correlations is needed, even for the linear term. -/
theorem split_pair {a b r u v R w : ℝ} (hw : 0 ≤ w)
    (hu : w * r^2 ≤ u * R^2) (hv : w * r^2 ≤ v * R^2) (ht : w ≤ u*v) :
    w * pairFourth a b r ≤ share a b u v R + share b a v u R := by
  have h : pairFourth a b r ≤ 488 * r^2 * (a^4+b^4) + 16 * a^2 * b^2 := by
    unfold pairFourth
    linarith only [sq_nonneg (r*a^2-a*b), sq_nonneg (r*b^2-a*b),
      sq_nonneg (r*(a^2-b^2))]
  unfold share
  linarith only [mul_le_mul_of_nonneg_left h hw,
    mul_le_mul_of_nonneg_right hu (show 0 ≤ a^4 by positivity),
    mul_le_mul_of_nonneg_right hv (show 0 ≤ b^4 by positivity),
    mul_le_mul_of_nonneg_right ht (show 0 ≤ a^2 * b^2 by positivity)]

variable (P : Finset ι) (a w : ι → ℝ) (R : ι → ι → ℝ)

theorem share_sum (hw : ∀ i ∈ P, 0 ≤ w i) (ha : ∀ i ∈ P, |a i| ≤ 4/25)
    (hm : ∑ i ∈ P, w i * a i ^ 2 ≤ 82/100)
    (hc : ∀ i ∈ P, ∑ j ∈ P, R i j ^ 2 ≤ 34/10) :
    32 * (∑ i ∈ P, ∑ j ∈ P, share (a i) (a j) (w i) (w j) (R i j)) ≤ 1300 := by
  let c : ℝ := 488 * (34/10) * (4/25)^2 + 8 * (82/100)
  have row (i : ι) (hi : i ∈ P) :
      ∑ j ∈ P, share (a i) (a j) (w i) (w j) (R i j) ≤ c * (w i * a i^2) := by
    have wi := hw i hi
    have ai : a i ^ 2 ≤ (4/25 : ℝ)^2 := by
      simpa using pow_le_pow_left₀ (abs_nonneg _) (ha i hi) 2
    unfold share
    rw [sum_add_distrib, ← sum_mul, ← mul_sum, ← mul_sum]
    calc
      _ ≤ 488 * (34/10) * (w i * a i^4) + 8 * (w i * a i^2) * (82/100) := by
        gcongr
        exact hc i hi
      _ ≤ _ := by
        unfold c
        linarith only [mul_le_mul_of_nonneg_left ai
          (show 0 ≤ w i * a i^2 by positivity)]
  have total := sum_le_sum row
  rw [← mul_sum] at total
  have hc' : 0 ≤ c := by unfold c; positivity
  have hh := total.trans (mul_le_mul_of_nonneg_left hm hc')
  unfold c at hh
  linarith only [hh]

/-- Includes both derivative prices. The denominator two counts unordered
pairs. The factor 32 accounts for the third derivative by evenness and
the fourth derivative directly. -/
theorem paired_row (r W : ι → ι → ℝ) (hw : ∀ i ∈ P, 0 ≤ w i)
    (ha : ∀ i ∈ P, |a i| ≤ 4/25) (hm : ∑ i ∈ P, w i * a i ^ 2 ≤ 82/100)
    (hc : ∀ i ∈ P, ∑ j ∈ P, R i j ^ 2 ≤ 34/10)
    (hs : ∀ i ∈ P, ∀ j ∈ P, R i j = R j i)
    (ht : ∀ i ∈ P, ∀ j ∈ P, 0 ≤ W i j ∧ W i j ≤ w i*w j ∧
        W i j * r i j ^ 2 ≤ w i * R i j ^ 2 ∧ W i j * r i j ^ 2 ≤ w j * R i j ^ 2) :
    32 * (∑ i ∈ P, ∑ j ∈ P, W i j * pairFourth (a i) (a j) (r i j)) / 2 ≤ 1300 := by
  let X i j := share (a i) (a j) (w i) (w j) (R i j)
  have h : (∑ i ∈ P, ∑ j ∈ P, W i j * pairFourth (a i) (a j) (r i j)) ≤
      ∑ i ∈ P, ∑ j ∈ P, (X i j + X j i) := by
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
    obtain ⟨h0,h1,h2,h3⟩ := ht i hi j hj
    unfold X
    rw [← hs i hi j hj]
    exact split_pair h0 h2 h3 h1
  simp only [sum_add_distrib] at h
  have hx : (∑ i ∈ P, ∑ j ∈ P, X j i) = ∑ i ∈ P, ∑ j ∈ P, X i j := sum_comm
  rw [hx] at h
  have hh : 32 * (∑ i ∈ P, ∑ j ∈ P, X i j) ≤ 1300 := share_sum P a w R hw ha hm hc
  linarith only [h,hh]

end Pair

section Harmonic

/-- Raw fifth cumulant, written recursively so that the signs of both
fourth and fifth terms can be checked on the same mixing law. -/
def fifthLog (m v c d e : ℝ) :=
  e - m*d - 4*(v-m^2)*c - 6*(c-3*m*v+2*m^3)*v - 4*fourthLog m v c d*m

theorem harmonic_cumulants :
    (8/45 - (1/3 : ℝ)^2) = 1/15 ∧
    fourthLog (1/3) (8/45) (4/35) (128/1575) = -2/675 ∧
    fifthLog (1/3) (8/45) (4/35) (128/1575) (128/2079) = -104/31185 := by
  norm_num [fifthLog,fourthLog]

/-- At slope matching, the nonlinear part of the polynomial is still
tapered. The resulting difference must be priced too. -/
theorem slope_split (a d P x : ℝ) :
    a - (d*x+(P-d*x)/(1+x^6)) = (a-P) + (P-d*x)*x^6/(1+x^6) := by
  field_simp
  ring

/-- The three-color Gaussian average of the fifth power of the energy
at radial displacement r, with variance v per component. -/
def heat (v r : ℝ) :=
  (r^10 + 55*v*r^8 + 990*v^2*r^6 + 6930*v^3*r^4 +
    17325*v^4*r^2 + 10395*v^5) / 32

def heatFourth (v r : ℝ) :=
  15/2 * (693*v^3 + 1485*v^2*r^2 + 385*v*r^4 + 21*r^6)

theorem heat_fourth (v r : ℝ) :
    deriv (deriv (deriv (deriv (heat v)))) r = heatFourth v r := by
  let f₁ (x : ℝ) := (10*x^9 + 440*v*x^7 + 5940*v^2*x^5 +
    27720*v^3*x^3 + 34650*v^4*x) / 32
  let f₂ (x : ℝ) := (90*x^8 + 3080*v*x^6 + 29700*v^2*x^4 +
    83160*v^3*x^2 + 34650*v^4) / 32
  let f₃ (x : ℝ) := (720*x^7 + 18480*v*x^5 + 118800*v^2*x^3 +
    166320*v^3*x) / 32
  have h₁ : deriv (heat v) = f₁ := by
    ext x
    unfold heat f₁
    simp (disch := fun_prop) only [deriv_div_const, deriv_fun_add,
      deriv_const_mul_field, deriv_pow_field, deriv_const']
    ring
  have h₂ : deriv f₁ = f₂ := by
    ext x
    unfold f₁ f₂
    simp (disch := fun_prop) only [deriv_div_const, deriv_fun_add,
      deriv_const_mul_field, deriv_pow_field, deriv_const_mul_id]
    ring
  have h₃ : deriv f₂ = f₃ := by
    ext x
    unfold f₂ f₃
    simp (disch := fun_prop) only [deriv_div_const, deriv_fun_add,
      deriv_const_mul_field, deriv_pow_field, deriv_const']
    ring
  rw [h₁,h₂,h₃]
  unfold f₃ heatFourth
  simp (disch := fun_prop) only [deriv_div_const, deriv_fun_add,
    deriv_const_mul_field, deriv_pow_field, deriv_const_mul_id]
  ring

theorem heat_bound {v r : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 138/100) (hr : |r| ≤ 34/100) :
    |heatFourth v r| ≤ 16200 := by
  have h : heatFourth v r = heatFourth v |r| := by
    simp only [heatFourth, Even.pow_abs (by decide : Even 2),
      Even.pow_abs (by decide : Even 4), Even.pow_abs (by decide : Even 6)]
  rw [h,abs_of_nonneg (by unfold heatFourth; positivity)]
  calc
    _ ≤ heatFourth (138/100) (34/100) := by unfold heatFourth; gcongr
    _ ≤ _ := by norm_num [heatFourth]

/-- Weighted endpoint bound before the asymptotic error, in units of
the leading quintic coefficient. -/
theorem quintic_row (P : Finset ι) (w b v r : ι → ℝ)
    (hw : ∀ i ∈ P, 0 ≤ w i) (hb : ∀ i ∈ P, |b i| ≤ 17/100)
    (hv : ∀ i ∈ P, v i ∈ Set.Icc (0:ℝ) (138/100))
    (hr : ∀ i ∈ P, |r i| ≤ 34/100)
    (hm : ∑ i ∈ P, w i * b i ^ 2 ≤ 1) :
    ∑ i ∈ P, 32 * w i * b i ^ 4 * |heatFourth (v i) (r i)| ≤ 15000 := by
  calc
    _ ≤ ∑ i ∈ P, 15000 * (w i * b i ^ 2) := by
      refine sum_le_sum fun i hi => ?_
      have wi := hw i hi
      have hh := heat_bound (hv i hi).1 (hv i hi).2 (hr i hi)
      have hh' : b i ^ 2 ≤ (17/100 : ℝ)^2 := by
        simpa using pow_le_pow_left₀ (abs_nonneg _) (hb i hi) 2
      have h := mul_le_mul_of_nonneg_left hh
        (show 0 ≤ 32 * w i * b i ^ 4 by positivity)
      linarith only [h, mul_le_mul_of_nonneg_left hh'
        (show 0 ≤ w i * b i ^ 2 by positivity), show 0 ≤ w i * b i ^ 2 by positivity]
    _ ≤ _ := by rw [← mul_sum]; linarith

end Harmonic

section Orders

/-- Keeping two powers of the small factor intact matters when
comparing the connected sum with a fifth-order input. -/
theorem order_payment {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hs : 13824*C*δ^2 ≤ 1/2) (k : ℕ) (hn : (k + 2 : ℝ)*δ ≤ 6) :
    (C * (k + 2 : ℝ)^3 * δ^5)^(k+2) ≤ 4096*C^2*δ^10*(1/2)^k := by
  have hh (n : ℕ) : (n : ℝ) ≤ 2^n := by
    have hu : n + 1 ≤ 2 ^ n := by
      induction n with
      | zero => norm_num
      | succ n ih => rw [pow_succ]; omega
    exact_mod_cast (show n ≤ 2 ^ n by omega)
  have hc : (k+2 : ℝ)^6 ≤ 64^(k+2) := by
    have h : (k+2 : ℝ) ≤ 2^(k+2) := by simpa using hh (k+2)
    calc
      _ ≤ (2^(k+2) : ℝ)^6 := by gcongr
      _ = _ := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hx : C * (k+2 : ℝ)^3 * δ^5 ≤ 216*C*δ^2 := by
    have h := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hn 3) (show 0 ≤ C*δ^2 by positivity)
    linarith only [h]
  calc
    _ = C^2 * δ^10 * (k+2 : ℝ)^6 * (C * (k+2 : ℝ)^3 * δ^5)^k := by
      rw [pow_add]; ring
    _ ≤ C^2 * δ^10 * 64^(k+2) * (216*C*δ^2)^k := by gcongr
    _ = 4096*C^2*δ^10*(13824*C*δ^2)^k := by
      rw [show (13824:ℝ)*C*δ^2 = 64*(216*C*δ^2) by ring, mul_pow (64 : ℝ) (216*C*δ^2) k, pow_add]
      ring
    _ ≤ _ := by gcongr

theorem connected_tail {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hs : 13824*C*δ^2 ≤ 1/2) (N : ℕ) (cost : ℕ → ℝ)
    (h : ∀ k ∈ range N, (k + 2 : ℝ)*δ ≤ 6 ∧
        cost (k+2) ≤ (C * (k + 2 : ℝ)^3 * δ^5)^(k+2)) :
    ∑ k ∈ range N, cost (k+2) ≤ 8192*C^2*δ^10 := by
  calc
    _ ≤ ∑ k ∈ range N, 4096*C^2*δ^10*(1/2)^k :=
      sum_le_sum fun k hk => (h k hk).2.trans (order_payment hC hδ hs k (h k hk).1)
    _ ≤ _ := by
      rw [← mul_sum]
      have h' := mul_le_mul_of_nonneg_left (sum_geometric_two_le N)
        (show 0 ≤ 4096*C^2*δ^10 by positivity)
      linarith only [h']

/-- Each of the four adjacent cubes supplies a signed zero sum including
the central plaquette. Only the other five faces enter the off-diagonal row. -/
theorem cube_row [DecidableEq ι] (S : Finset ι) (boxes : Fin 4 → Finset ι)
    (hsub : ∀ k, boxes k ⊆ S) (hd : Pairwise (fun i j => Disjoint (boxes i) (boxes j)))
    (c : ι → ℝ) (term : Fin 4 → ι → ℝ) (v : ℝ)
    (hc : ∀ k, |∑ j ∈ boxes k, term k j| = v)
    (hs : ∀ k, ∀ j ∈ boxes k, |term k j| = |c j|) :
    4*v ≤ ∑ j ∈ S, |c j| := by
  have hh (k : Fin 4) : v ≤ ∑ j ∈ boxes k, |c j| := by
    calc
      v = _ := (hc k).symm
      _ ≤ ∑ j ∈ boxes k, |term k j| := abs_sum_le_sum_abs _ _
      _ = _ := sum_congr rfl (hs k)
  have hu : (univ.biUnion boxes) ⊆ S := by
    intro j hj
    obtain ⟨k,_,hk⟩ := mem_biUnion.mp hj
    exact hsub k hk
  calc
    4*v = ∑ _k : Fin 4, v := by simp
    _ ≤ ∑ k : Fin 4, ∑ j ∈ boxes k, |c j| := sum_le_sum fun k _ => hh k
    _ = ∑ j ∈ univ.biUnion boxes, |c j| := (sum_biUnion (fun i _ j _ hij => hd hij)).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => abs_nonneg _)

/-- The absolute path comparison with the local quadratic Hermite
coefficient grows even before any spatial weight is applied. -/
def pathSum (S : Finset ι) (K : ι → ι → ℝ) (v : ι → ℝ) : ℕ → ι → ℝ
  | 0 => v
  | n+1 => fun i => ∑ j ∈ S, K i j * pathSum S K v n j

theorem path_growth (S : Finset ι) (K : ι → ι → ℝ) (v : ι → ℝ)
    (hk : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ K i j)
    (h : ∀ i ∈ S, 13/5 * v i ≤ ∑ j ∈ S, K i j * v j)
    (m : ℕ) : ∀ i ∈ S, (13/5)^m * v i ≤ pathSum S K v m i := by
  induction m with
  | zero => simp [pathSum]
  | succ m ih =>
    intro i hi
    rw [pow_succ, mul_assoc, pathSum]
    refine le_trans (mul_le_mul_of_nonneg_left (h i hi) (by positivity)) ?_
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (ih j hj) (hk i hi j hj)

end Orders

end Mettapedia.QuantumTheory.YangMills.WilsonConnectedResponse
