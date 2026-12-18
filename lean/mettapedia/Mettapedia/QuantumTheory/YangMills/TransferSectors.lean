import Mettapedia.QuantumTheory.YangMills.TransferProjection

/-!
# Comparing neutral and periodic trace weights

An inequality on cylinders of arbitrary integer length bounds each
individual weight, with no prefactor. Apply it in every spatial sector
before summing. The resulting bound on purity needs neither a chosen
eigenbasis shared by distinct sectors nor a simple largest weight.
-/

set_option autoImplicit false
noncomputable section

open Finset MeasureTheory

namespace Mettapedia.QuantumTheory.YangMills.TransferSectors

/-- The parameter counts positive integer multiples of an even period. -/
def Moments (X : ℕ → ℝ) : Prop :=
  ∃ (ι : Type) (w : ι → ℝ), (∀ i, 0 ≤ w i) ∧
    ∀ q : ℕ, 0 < q → HasSum (fun i => (w i)^q) (X q)

namespace Moments

variable {X Y : ℕ → ℝ}

theorem scale {F : ℕ → ℝ} (h : ∃ (ι : Type) (w : ι → ℝ), (∀ i, 0 ≤ w i) ∧
    ∀ n : ℕ, HasSum (fun i => (w i)^(n+1)) (F n)) {t : ℕ} (ht : 0 < t) :
    Moments (fun q => F (t*q-1)) := by
  obtain ⟨ι,w,hp,hs⟩ := h
  refine ⟨ι,fun i => w i ^ t,fun i => pow_nonneg (hp i) _,fun q hq => ?_⟩
  have hh := hs (t*q-1)
  rw [Nat.sub_add_cancel (show 1 ≤ t*q from Nat.mul_pos ht hq)] at hh
  simp_rw [← pow_mul]
  exact hh

theorem nonneg (h : Moments X) {n : ℕ} (hn : 0 < n) : 0 ≤ X n := by
  obtain ⟨_,_,hp,hs⟩ := h
  exact (hs n hn).nonneg (fun i => pow_nonneg (hp i) _)

theorem power_le (h : Moments X) {n : ℕ} (hn : 0 < n) : X n ≤ X 1 ^ n := by
  obtain ⟨ι,w,hp,hs⟩ := h
  have h1 : HasSum w (X 1) := by simpa using hs 1 (by decide)
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [pow_succ]
  refine hasSum_le ?_ (hs (a+1) hn) (h1.mul_left _)
  intro i
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hp i)
    ((h1.summable.le_tsum i (fun j _ => hp j)).trans_eq h1.tsum_eq) a) (hp i)

/-- Any fixed multiplicative comparison suffices. -/
theorem dominate (hx : Moments X) (hy : Moments Y) {C : ℝ} (hc : 1 ≤ C)
    (h : ∀ q : ℕ, 0 < q → X q ≤ C * Y q) : X 2 ≤ X 1 * Y 1 := by
  obtain ⟨ι,w,hp,hs⟩ := hx
  have h1 : HasSum w (X 1) := by simpa using hs 1 (by decide)
  refine hasSum_le ?_ (hs 2 (by decide)) (h1.mul_right _)
  intro i
  rw [sq]
  apply mul_le_mul_of_nonneg_left _ (hp i)
  by_contra! hlt
  have hw := (hy.nonneg (n := 1) (by decide)).trans_lt hlt
  have hc' : 0 < C := by linarith
  obtain ⟨q,hq⟩ := exists_pow_lt_of_lt_one (show 0 < 1/C by positivity)
    ((div_lt_one hw).mpr hlt)
  have hq' : 0 < q := by
    by_contra! he
    rw [show q = 0 by omega,pow_zero,lt_div_iff₀ hc'] at hq
    linarith
  have he := ((hs q hq').summable.le_tsum i (fun j _ => pow_nonneg (hp j) _)).trans_eq
    (hs q hq').tsum_eq
  have hf := (he.trans (h q hq')).trans
    (mul_le_mul_of_nonneg_left (hy.power_le hq') hc'.le)
  rw [div_pow, div_lt_div_iff₀ (by positivity) hc'] at hq
  linarith

end Moments

open CompactTransferGap.IntegralKernel

variable {G : Type} [AddCommGroup G] [Fintype G]

/-- Neutral trace in one fixed spatial sector. -/
def neutral (Z : ℕ → G → ℝ) (q : ℕ) := (∑ g, Z q g) / Fintype.card G

structure Sector (Z : ℕ → G → ℝ) : Prop where
  positive : ∀ q g, 0 ≤ Z q g
  upper : ∀ q g, Z q g ≤ Z q 0
  periodic : Moments (fun q => Z q 0)
  invariant : Moments (neutral Z)
  spectrum : ∀ χ : G → ℝ, (∀ g h, χ (g + h) = χ g * χ h) → χ 0 = 1 →
    Moments (fun q => (∑ g, χ g * Z q g) / Fintype.card G)
  fold : ∀ g, 2 * Z 2 0 ≤ Z 1 0 ^ 2 + Z 1 g ^ 2

namespace Sector

theorem of_kernel {X : Type} [TopologicalSpace X] [MeasurableSpace X] [CompactSpace X]
    [BorelSpace X] [SecondCountableTopology X] {μ : Measure X} [IsProbabilityMeasure μ]
    (S : SignAction G X μ) {K : C(X × X, ℝ)} (hp : ∀ p, 0 ≤ K p)
    (hs : ∀ x y, K (x,y) = K (y,x)) (hK : S.Commutes K)
    {t : ℕ} (ht : 0 < t) (Z : ℕ → G → ℝ)
    (he : ∀ q g, Z q g = S.twisted K (t*q-1) g) : Sector Z where
  positive q g := by
    rw [he]
    exact integral_nonneg fun _ => kernelPower_nonneg μ hp _ _
  upper q g := by rw [he,he]; exact S.twisted_le g hs hK _
  periodic := by
    simp_rw [he]
    exact Moments.scale (S.periodic_spectrum hs) ht
  invariant := by
    unfold neutral
    simp_rw [he]
    simpa only [one_mul] using Moments.scale
      (S.character_spectrum (χ := fun _ => 1) (by simp) rfl hs hK) ht
  spectrum χ hc h0 := by
    simp_rw [he]
    exact Moments.scale (S.character_spectrum hc h0 hs hK) ht
  fold g := by
    have hu := (Moments.scale (S.binary_spectrum g (s := 1) (by norm_num) hs hK)
      ht).power_le (n := 2) (by decide)
    have hv := (Moments.scale (S.binary_spectrum g (s := -1) (by norm_num) hs hK)
      ht).power_le (n := 2) (by decide)
    simp_rw [he]
    linarith

variable {Z : ℕ → G → ℝ}

theorem signed (h : Sector Z) (χ : G → ℝ)
    (hc : ∀ g k, χ (g + k) = χ g * χ k) (h0 : χ 0 = 1) :
    0 ≤ ∑ g, χ g * Z 1 g := by
  have he := (h.spectrum χ hc h0).nonneg (n := 1) (by decide)
  rwa [le_div_iff₀ (by positivity),zero_mul] at he

theorem neutral_le (h : Sector Z) (q : ℕ) : neutral Z q ≤ Z q 0 := by
  rw [neutral,div_le_iff₀ (by positivity),mul_comm]
  simpa only [sum_const,card_univ,nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun g _ => h.upper q g)

theorem index_le (h : Sector Z) (q : ℕ) : Z q 0 ≤ Fintype.card G * neutral Z q := by
  rw [neutral,mul_div_cancel₀ _ (by positivity)]
  exact single_le_sum (fun g _ => h.positive q g) (mem_univ _)

theorem bound (h : Sector Z) : Z 2 0 ≤ Z 1 0 * neutral Z 1 :=
  h.periodic.dominate h.invariant
    (by exact_mod_cast Fintype.card_pos (α := G)) (fun q _ => h.index_le q)

theorem compare {W : ℕ → G → ℝ} (h : Sector Z) (hw : Sector W)
    (hle : ∀ q : ℕ, 0 < q → W q 0 ≤ Z q 0) : neutral W 2 ≤ neutral W 1 * neutral Z 1 :=
  hw.invariant.dominate h.invariant (by exact_mod_cast Fintype.card_pos (α := G))
    (fun q hq => (hw.neutral_le q).trans ((hle q hq).trans (h.index_le q)))

end Sector
end Mettapedia.QuantumTheory.YangMills.TransferSectors
