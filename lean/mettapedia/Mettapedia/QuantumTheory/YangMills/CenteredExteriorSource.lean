import Mettapedia.QuantumTheory.YangMills.CenteredExteriorEnergy

/-!
# Exponential curvature tests on the exact exterior density

The cost of a test is a sum over just the observed links in the
corresponding stencil. Precision can vary across the lattice. Both
sides of the comparison integrate with the normalized SU(2) kernels.
The comparison retains the density at every fixed exterior, allowing
the next step to use a different removed set.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Finset
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.CenteredTileBound.Exchange

open CenteredConnectors CenteredWords SU2CenteredBlock SU2CenteredBlock.Exterior
open SU2WilsonBlockPilot (SU2)
open Mettapedia.Combinatorics.PolymerGas.CoverBox
open Mettapedia.Combinatorics.PolymerGas.CoverBox.Packing
open SU2WilsonAveragedKernel (rho rho_pos)
open SU2WilsonForwardNoise (one_link square_nonneg)
open CompactTransferGap.IntegralKernel (integrable_continuous_fun)

variable {n : Axis → ℕ} [∀ i, NeZero (n i)] {k l : ℕ}

namespace Test

def admissible (L : Finset (Box n × Axis)) (s a : Box n × Axis → ℝ) (u : ℝ) :=
  ∀ i ∈ L, 0 ≤ s i ∧ 0 < a i ∧ a i ≤ 1 ∧ u ≤ (1-a i) * s i/2

def reduced (L : Finset (Box n × Axis)) (s a : Box n × Axis → ℝ) :=
  fun i => if i ∈ L then a i * s i else s i

def price (L : Finset (Box n × Axis)) (a : Box n × Axis → ℝ) :=
  ∑ i ∈ L, -(3/2 * Real.log (a i))

variable (L S : Finset (Box n × Axis)) (s a : Box n × Axis → ℝ)

omit [∀ i, NeZero (n i)] in
theorem half {r u : ℝ} (hr : 0 ≤ r) (hu : u ≤ r/4) :
    admissible L (fun _ => r) (fun _ => 1/2) u :=
  fun _ _ => ⟨hr,by norm_num,by norm_num,by linarith⟩

omit [∀ i, NeZero (n i)] in
theorem half_price : price L (fun _ => 1/2) = L.card * (3/2 * Real.log 2) := by
  simp [price]

omit [∀ i, NeZero (n i)] in
theorem compare_density {u : ℝ} (ha : admissible L s a u) (hl : L ⊆ S)
    (U : Config (dilate k n)) (V : Config n) :
    Real.exp (u * linkNoise U V L) * restricted k n s S (V,U) ≤
      Real.exp (price L a) * restricted k n (reduced L s a) S (V,U) := by
  let q := (rectangle k n).center U
  have he (r : Box n × Axis → ℝ) : 0 < restricted k n r S (V,U) :=
    prod_pos fun _ _ => rho_pos _ _ _
  apply (Real.log_le_log_iff (mul_pos (Real.exp_pos _) (he _))
    (mul_pos (Real.exp_pos _) (he _))).mp
  have hlr (r : Box n × Axis → ℝ) : Real.log (restricted k n r S (V,U)) =
      ∑ i ∈ S, Real.log (rho (r i) (q i) (V i)) :=
    Real.log_prod fun _ _ => (rho_pos _ _ _).ne'
  rw [Real.log_mul (Real.exp_pos _).ne' (he _).ne',
    Real.log_mul (Real.exp_pos _).ne' (he _).ne',Real.log_exp,Real.log_exp,
    hlr,hlr]
  apply (show ∀ x y z w : ℝ, x-z ≤ w-y → x+y ≤ z+w by intros; linarith)
  rw [price,linkNoise,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
  refine le_trans ?_ (le_of_eq (sum_subset hl ?_))
  · apply sum_le_sum
    intro i hi
    obtain ⟨hs,hp,ho,hu⟩ := ha i hi
    simp only [reduced,ite_eq_left hi]
    change u * SU2WilsonForwardNoise.square (q i) (V i) - _ ≤ _
    linarith only [one_link hp ho hs (q i) (V i),
      mul_le_mul_of_nonneg_right hu (square_nonneg (q i) (V i))]
  · intro i _ hi
    simp [reduced,hi]

private theorem propagate {x y g n u v r d w z c t : ℝ} (ht : 0 ≤ t)
    (hu : 0 ≤ u) (hw : 0 ≤ w) (hr : 0 ≤ r)
    (hb : y + g ≤ x + n)
    (hd : Real.exp (t*n) * u ≤ Real.exp d * v)
    (hi : Real.exp (t*x) * w ≤ Real.exp c * z) :
    Real.exp (t*y) * (w * (r * Real.exp (t*g)) * u) ≤
      Real.exp (c+d) * (z * r * v) := by
  have hh : Real.exp (t*y+t*g) ≤ Real.exp (t*x+t*n) :=
    Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hb ht])
  calc
    _ = Real.exp (t*y+t*g) * (w*r*u) := by rw [Real.exp_add]; ring
    _ ≤ Real.exp (t*x+t*n) * (w*r*u) :=
      mul_le_mul_of_nonneg_right hh (mul_nonneg (mul_nonneg hw hr) hu)
    _ = (Real.exp (t*x)*w) * r * (Real.exp (t*n)*u) := by rw [Real.exp_add]; ring
    _ ≤ (Real.exp c*z) * r * (Real.exp d*v) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hi hr) hd (mul_nonneg (Real.exp_pos _).le hu)
        (mul_nonneg ((mul_nonneg (Real.exp_pos _).le hw).trans hi) hr)
    _ = _ := by rw [Real.exp_add]; ring

def reward (k l : ℕ) (q : Budget) (t : ℝ) (O : Set (Box (dilate k n)))
    (P : Finset (Box (dilate k n))) : C(Pair k n, ℝ) :=
  ⟨fun z => Real.exp (t * observedCredit k l q (Exterior.kept O) P z.2), by fun_prop⟩

theorem reward_local (q : Budget) (t : ℝ) (O : Set (Box (dilate k n))) (B : Set (Box n))
    (P : Finset (Box (dilate k n))) :
    Local O B (reward k l q t O P) := by
  intro _ _ U W _ he
  exact congrArg (fun z => Real.exp (t*z)) (observedCredit_local q (Exterior.kept O) U P
    (W := W) (fun i hi => he i (mem_kept.mp hi)) k l)

variable {s a} {O : Set (Box (dilate k n))} {B : Set (Box n)}
  {A : C(Pair k n, ℝ)} {q p : Budget} {t c : ℝ}
  {W Z : C(Config (dilate k n), ℝ)}

/-- Propagate a pointwise exterior comparison. An arbitrary nonnegative
observable of the two exteriors can multiply both kernels. Only the first
kernel also includes the exponential of the proved input saving. -/
theorem transfer (H : Finset (Box n)) (P : Finset (Box (dilate k n)))
    (hk : 1 ≤ k) (hq : 4*q.base ≤ (radius k)^2) (hp : p.Follows q)
    (hl : 2*l ≤ (2*k+1)^q.h) (hin : ∀ x ∈ H, box (patchRadius k) (anchor k n x) ⊆ P)
    (ho : Set.MapsTo (parent k n) O B)
    (ht : 0 ≤ t) (ha : admissible (tollLinks H ∩ Exterior.kept B) s a (t*noisePrice k))
    (hA : Local O B A) (hn : ∀ z, 0 ≤ A z)
    (hw : ∀ U, 0 ≤ mass O W U)
    (hi : ∀ U, Real.exp (t * observedBudget k q (Exterior.kept O) P U) * mass O W U ≤
      Real.exp c * mass O Z U) (V : Config n) :
    Real.exp (t * observedBudget k p (Exterior.kept B) H V) *
        mass B (update s (A * reward k l q t O P) W) V ≤
      Real.exp (c + price (tollLinks H ∩ Exterior.kept B) a) *
        mass B (update (reduced (tollLinks H ∩ Exterior.kept B) s a) A Z) V := by
  have hL : Local O B (A * reward k l q t O P) := by
    intro v v' U U' hv hu
    exact congrArg₂ (· * ·) (hA v v' U U' hv hu)
      (reward_local q t O B P v v' U U' hv hu)
  rw [exterior_law ho (t := s) (fun _ _ => rfl) W hL,
    exterior_law ho (t := reduced _ s a) (fun _ _ => rfl) Z hA,
    ← integral_const_mul,← integral_const_mul]
  apply integral_mono (integrable_continuous_fun _ (by fun_prop))
    (integrable_continuous_fun _ (by fun_prop))
  intro U
  have hh := compare_density _ (Exterior.kept B) s a ha inter_subset_right U V
  rw [mul_assoc t] at hh
  exact propagate ht (prod_nonneg fun _ _ => (rho_pos _ _ _).le) (hw U) (hn (V,U))
    (observedBudget_step q p (Exterior.kept B) V H (Exterior.kept O) U P hk hq hp hl hin
      (exterior_determines H ho)) hh (hi U)

end Test

end Mettapedia.QuantumTheory.YangMills.CenteredTileBound.Exchange
