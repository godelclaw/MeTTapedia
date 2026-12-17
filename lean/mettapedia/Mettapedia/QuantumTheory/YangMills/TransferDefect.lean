import Mettapedia.QuantumTheory.YangMills.TransferTrace

/-!
# Decay of the even box defect

The one-direction estimate keeps the square of the mass outside
the heaviest state. This improves the seed size in four dimensions.
-/

noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Topology

namespace Mettapedia.QuantumTheory.YangMills.CompactTransferGap

namespace CompactSpectral

private theorem peak {ι : Type*} (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) {A : ℝ}
    (h : HasSum w A) (ha : 0 < A) :
    ∃ k, 0 < w k ∧ ∀ i, w i ≤ w k := by
  classical
  have he : ∃ i, 0 < w i := by
    by_contra! hle
    have hz : w = fun _ => 0 := funext fun i => le_antisymm (hle i) (hw i)
    rw [hz] at h
    exact ha.ne' (h.unique hasSum_zero)
  obtain ⟨i, hi⟩ := he
  have hf : {j | w i ≤ w j}.Finite := by
    have hlt := h.summable.tendsto_cofinite_zero.eventually (gt_mem_nhds hi)
    simpa [Filter.eventually_cofinite] using hlt
  obtain ⟨k, _, hk⟩ := hf.toFinset.exists_max_image w
    ⟨i, hf.mem_toFinset.mpr (le_refl (w i))⟩
  have hik := hk i (hf.mem_toFinset.mpr (le_refl (w i)))
  refine ⟨k, hi.trans_le hik, fun j => ?_⟩
  rcases le_total (w i) (w j) with hj|hj
  · exact hk j (hf.mem_toFinset.mpr hj)
  · exact hj.trans hik

private theorem defect_scalar {A B C a : ℝ}
    (ha : 0 < a) (haA : a ≤ A) (hb : 0 < B)
    (hB : B ≤ a*A) (hu : B - a^2 ≤ (A-a)^2) (hC : (a^2)^2 ≤ C) :
    0 ≤ 2*Real.log A - Real.log B ∧
    (2*Real.log A - Real.log B ≤ 1/10 →
      2*Real.log B - Real.log C ≤ 16/25 * (2*Real.log A - Real.log B)^2) := by
  let p := 2*Real.log A - Real.log B
  have hA := ha.trans_le haA
  have hh : A^2 - B ≤ p * A^2 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < B / A^2 by positivity)
    rw [Real.log_div hb.ne' (by positivity), Real.log_pow, Nat.cast_ofNat] at h
    have h' : 1 - p ≤ B / A^2 := by unfold p; linarith
    linarith only [(le_div_iff₀ (by positivity : 0 < A^2)).mp h']
  have hp : 0 ≤ p := by
    apply nonneg_of_mul_nonneg_left _ (by positivity : 0 < A^2)
    nlinarith only [hh, hB, mul_le_mul_of_nonneg_right haA hA.le]
  refine ⟨hp, fun (h : p ≤ 1/10) => ?_⟩
  have h9 : 9*A ≤ 10*a := by
    apply le_of_mul_le_mul_right _ hA
    linarith only [hB, hh, mul_le_mul_of_nonneg_right h (sq_nonneg A)]
  have h17 : 17*A ≤ 18*a := by
    apply le_of_mul_le_mul_right _ hA
    linarith only [hu, hh, mul_le_mul_of_nonneg_right h (sq_nonneg A),
      mul_le_mul_of_nonneg_right h9 (sub_nonneg.mpr haA)]
  have hu' : (A-a)^2 ≤ (162/289*p)^2 * a^2 := by
    rw [← mul_pow]
    apply (sq_le_sq₀ (sub_nonneg.mpr haA) (by positivity)).mpr
    apply le_of_mul_le_mul_left _ ha
    linarith only [hu, hh, mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) h17 2) hp]
  have hl := Real.log_le_sub_one_of_pos (show 0 < B / a^2 by positivity)
  rw [Real.log_div hb.ne' (by positivity)] at hl
  have hl' : 1 + (Real.log B - Real.log (a^2)) ≤ B/a^2 := by linarith
  have hlog := Real.log_le_log (by positivity) hC
  rw [Real.log_pow (a^2), Nat.cast_ofNat] at hlog
  have hsmall : Real.log B - Real.log (a^2) ≤ (162/289*p)^2 := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < a^2)
    linarith only [hu, hu', (le_div_iff₀ (by positivity : 0 < a^2)).mp hl']
  change 2*Real.log B - Real.log C ≤ 16/25*p^2
  linarith only [hsmall, hlog, sq_nonneg p]

/-- Purity bound from three even traces of a common operator. -/
theorem trace_defect {ι : Type*} (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    {A B C : ℝ} (hA : HasSum w A) (hB : HasSum (fun i => (w i)^2) B)
    (hC : HasSum (fun i => ((w i)^2)^2) C)
    (ha : 0 < A) (hb : 0 < B) :
    0 ≤ 2*Real.log A - Real.log B ∧
    (2*Real.log A - Real.log B ≤ 1/10 →
      2*Real.log B - Real.log C ≤ 16/25 * (2*Real.log A - Real.log B)^2) := by
  classical
  obtain ⟨k, hk, hmax⟩ := peak w hw hA ha
  have hle := (hA.summable.le_tsum k (fun j _ => hw j)).trans_eq hA.tsum_eq
  apply defect_scalar hk hle hb
  · exact hasSum_le (fun j => by
      change w j ^ 2 ≤ w k * w j
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hmax j) (hw j)) hB (hA.mul_left (w k))
  · have h := hA.sub (hasSum_ite_eq k (w k))
    have hn (j : ι) : 0 ≤ w j - (if j = k then w k else 0) := by
      split_ifs with hj
      · simp [hj]
      · simpa using hw j
    rw [sq (A - w k)]
    refine hasSum_le (fun j => ?_) (hB.sub (hasSum_ite_eq k (w k ^ 2)))
      (h.mul_left (A - w k))
    have hj := mul_le_mul_of_nonneg_right
      ((h.summable.le_tsum j (fun i _ => hn i)).trans_eq h.tsum_eq) (hn j)
    by_cases hjk : j = k
    · simp [hjk]
    · simpa [hjk, sq] using hj
  · exact (hC.summable.le_tsum k (fun j _ => sq_nonneg _)).trans_eq hC.tsum_eq

end CompactSpectral

namespace WilsonCompact

universe u

variable {E : Type u} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  (ν₀ : Measure E) [IsProbabilityMeasure ν₀]

/-- Cylinder estimate for the actual Wilson measure, with time extents
t + 3, 2(t + 3), and 4(t + 3). The spatial side is L + 3. -/
theorem wilson_defect (d L : ℕ) (ψ : E → ℝ) (hψ : Continuous ψ) (β : ℝ)
    (hclass : ∀ g h, ψ (g * h * g⁻¹) = ψ h) (hinv : ∀ g, ψ g⁻¹ = ψ g)
    (hν : ν₀.map Inv.inv = ν₀) (t : ℕ) (heven : Even (t+3)) :
    let f := fun T => Real.log (partition ν₀ d L ψ β T)
    0 ≤ 2*f t - f (2*t+3) ∧ (2*f t - f (2*t+3) ≤ 1/10 →
      2*f (2*t+3) - f (4*t+9) ≤ 16/25 * (2*f t - f (2*t+3))^2) := by
  obtain ⟨ι, _, e, _, htr⟩ := even_wilson_trace ν₀ d L ψ hψ β hclass hinv hν
  obtain ⟨k, hk⟩ := heven
  apply CompactSpectral.trace_defect (fun i => (e i) ^ (t+3)) _
    (htr t (k-1) (by omega)) _ _ (partition_pos ν₀ d L ψ hψ β t)
    (partition_pos ν₀ d L ψ hψ β (2*t+3))
  · intro i
    rw [hk, pow_add]
    exact mul_self_nonneg _
  · simp_rw [← pow_mul, show (t+3)*2 = 2*t+3+3 by omega]
    exact htr (2*t+3) (t+2) (by omega)
  · simp_rw [← pow_mul, show (t+3)*2*2 = 4*t+9+3 by omega]
    exact htr (4*t+9) (2*t+5) (by omega)

end WilsonCompact
end Mettapedia.QuantumTheory.YangMills.CompactTransferGap

namespace Mettapedia.QuantumTheory.YangMills.TransferDefect

variable {X : Type*} (d : Fin 4 → X → X) (f : X → ℝ)

/-- Double each side of a rectangle. -/
def double (x : X) := d 3 (d 2 (d 1 (d 0 x)))

def axial (i : Fin 4) (x : X) := 2*f x - f (d i x)

def defect (x : X) := 16*f x - f (double d x)

private theorem telescope (x : X) :
    defect d f x = 8*axial d f 0 x + 4*axial d f 1 (d 0 x) +
      2*axial d f 2 (d 1 (d 0 x)) + axial d f 3 (d 2 (d 1 (d 0 x))) := by
  unfold defect double axial
  ring

variable (comm : ∀ i j, Function.Commute (d i) (d j))
  (step : ∀ i x, 0 ≤ axial d f i x ∧ (axial d f i x ≤ 1/10 →
     axial d f i (d i x) ≤ 16/25 * (axial d f i x)^2))

include step in
theorem nonneg (x : X) : 0 ≤ defect d f x := by
  rw [telescope]
  exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (step _ _).1)
    (mul_nonneg (by norm_num) (step _ _).1)) (mul_nonneg (by norm_num) (step _ _).1))
    (step _ _).1

include comm step in
private theorem axial_double (x : X) (i : Fin 4) (h : defect d f x ≤ 1/10) :
    axial d f i (double d x) ≤ 16/25 * (defect d f x)^2 := by
  have aux (a b c : Fin 4) (he : double d x = d i (d c (d b (d a x)))) :
      axial d f i (double d x) ≤ 16/25 * (defect d f x)^2 := by
    let y := d c (d b (d a x))
    have hle : axial d f i y ≤ defect d f x := by
      unfold defect
      rw [he]
      have h₁ := (step a x).1
      have h₂ := (step b (d a x)).1
      have h₃ := (step c (d b (d a x))).1
      unfold y
      unfold axial at *
      linarith only [h₁, h₂, h₃]
    rw [he]
    exact ((step i y).2 (hle.trans h)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (step i y).1 hle 2) (by norm_num))
  fin_cases i
  · apply aux 1 2 3
    unfold double
    rw [comm 1 0 _, comm 2 0 _, comm 3 0 _]
    rfl
  · apply aux 0 2 3
    unfold double
    rw [comm 2 1 _, comm 3 1 _]
    rfl
  · apply aux 0 1 3
    unfold double
    rw [comm 3 2 _]
    rfl
  · exact aux 0 1 2 rfl

include comm step in
private theorem stretch (x : X) (i : Fin 4) (h : defect d f x ≤ 1/10) :
    defect d f (d i x) ≤ 258/125 * defect d f x := by
  have he : double d (d i x) = d i (double d x) := by
    unfold double
    rw [comm 0 i _, comm 1 i _, comm 2 i _, comm 3 i _]
  have hid : defect d f (d i x) =
      2*defect d f x - 16*axial d f i x + axial d f i (double d x) := by
    unfold defect axial
    rw [he]
    ring
  rw [hid]
  linarith only [(step i x).1, axial_double d f comm step x i h,
    mul_le_mul_of_nonneg_left h (nonneg d f step x)]

include comm step in
/-- A seed of size 1/100 suffices under the axial trace inequality. -/
theorem defect_double (x : X) (hx : defect d f x ≤ 1/100) :
    defect d f (double d x) ≤ 90 * (defect d f x)^2 := by
  let x₁ := d 0 x
  let x₂ := d 1 x₁
  let x₃ := d 2 x₂
  let a : ℝ := 258/125
  have bound (z : X) (i : Fin 4) (j : ℕ) (hj : a^j ≤ 10)
      (hz : defect d f z ≤ a^j * defect d f x) :
      defect d f (d i z) ≤ a^(j+1) * defect d f x ∧
        axial d f i (double d z) ≤ 16/25 * (a^j * defect d f x)^2 := by
    have hu : defect d f z ≤ 1/10 := hz.trans
      ((mul_le_mul hj hx (nonneg d f step x) (by norm_num)).trans (by norm_num))
    constructor
    · refine (stretch d f comm step z i hu).trans ?_
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left hz (by norm_num)
    · exact (axial_double d f comm step z i hu).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (nonneg d f step z) hz 2) (by norm_num))
  obtain ⟨h₁, r₀⟩ := bound x 0 0 (by norm_num) (by simp)
  obtain ⟨h₂, r₁⟩ := bound x₁ 1 1 (by unfold a; norm_num) h₁
  obtain ⟨h₃, r₂⟩ := bound x₂ 2 2 (by unfold a; norm_num) h₂
  have r₃ := (bound x₃ 3 3 (by unfold a; norm_num) h₃).2
  have he (z : X) (i : Fin 4) : d i (double d z) = double d (d i z) := by
    unfold double
    rw [comm i 3 _, comm i 2 _, comm i 1 _, comm i 0 _]
  rw [telescope, he, he, he]
  unfold x₃ x₂ x₁ a at *
  linarith only [r₀, r₁, r₂, r₃, sq_nonneg (defect d f x)]

include comm step in
theorem iterate (x : X) (hx : defect d f x ≤ 1/100) (k : ℕ) :
    90 * defect d f ((double d)^[k] x) ≤ (9/10)^(2^k) := by
  induction k with
  | zero =>
    simp only [Function.iterate_zero_apply, pow_zero, pow_one]
    linarith
  | succ k ih =>
    let z := (double d)^[k] x
    have hu : (9/10:ℝ)^(2^k) ≤ 9/10 := pow_le_of_le_one (by norm_num)
      (by norm_num) (by positivity)
    have hz : defect d f z ≤ 1/100 := by unfold z; linarith
    rw [Function.iterate_succ_apply', pow_succ, pow_mul]
    have hs := pow_le_pow_left₀ (mul_nonneg (by norm_num) (nonneg d f step z)) ih 2
    change 90 * defect d f (double d z) ≤ _
    linarith only [hs, defect_double d f comm step z hz]

include comm step in
/-- Reach the smaller seed by increasing the side length by a factor of 64. -/
theorem six_doublings (x : X) (hx : defect d f x ≤ 1/100) :
    defect d f ((double d)^[6] x) ≤ 1/2^14 := by
  have h := iterate d f comm step x hx 6
  have hsmall : (9/10:ℝ)^(2^6 : ℕ) ≤ 90/2^14 := by norm_num
  linarith only [h.trans hsmall]

end Mettapedia.QuantumTheory.YangMills.TransferDefect
