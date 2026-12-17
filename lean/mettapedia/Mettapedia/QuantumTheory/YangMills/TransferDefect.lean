import Mettapedia.QuantumTheory.YangMills.TransferTrace

/-!
# Decay of the even box defect

A sharp inequality for the off-diagonal trace weights yields both a
four-direction test and a test at a single time length equal to half
the spatial side. The latter uses three successive transverse doublings.
-/

noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Topology

namespace Mettapedia.QuantumTheory.YangMills.CompactTransferGap

namespace CompactSpectral

/-- For nonnegative trace weights the sum of the squares off the diagonal
is at most half the square of the sum off the diagonal. Each unordered
pair occurs twice. Equality is possible on two states. -/
theorem off_diagonal {ι : Type*} (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    {A B C : ℝ} (hA : HasSum w A) (hB : HasSum (fun i => (w i)^2) B)
    (hC : HasSum (fun i => ((w i)^2)^2) C) :
    B ≤ A^2 ∧ 2 * (B^2 - C) ≤ (A^2 - B)^2 := by
  have ha (i : ι) := (hA.summable.le_tsum i (fun j _ => hw j)).trans_eq hA.tsum_eq
  constructor
  · rw [sq]
    exact hasSum_le (fun i => by rw [sq]; exact mul_le_mul_of_nonneg_right (ha i) (hw i))
      hB (hA.mul_left A)
  · classical
    have row (i : ι) : 2 * (w i)^2 * (B - w i^2) ≤ (A^2 - B) * w i * (A - w i) := by
      have h := hA.sub (hasSum_ite_eq i (w i))
      have hn (j : ι) : 0 ≤ w j - (if j = i then w i else 0) := by
        split_ifs with hj
        · simp [hj]
        · simpa using hw j
      have hd : B - w i^2 ≤ (A - w i)^2 := by
        rw [sq (A-w i)]
        refine hasSum_le (fun j => ?_) (hB.sub (hasSum_ite_eq i (w i ^ 2)))
          (h.mul_left (A - w i))
        have hj := mul_le_mul_of_nonneg_right
          ((h.summable.le_tsum j (fun k _ => hn k)).trans_eq h.tsum_eq) (hn j)
        by_cases hji : j = i
        · simp [hji]
        · simpa [hji, sq] using hj
      have hi := mul_nonneg (hw i) (sub_nonneg.mpr (ha i))
      calc
        _ ≤ 2 * (w i)^2 * (A - w i)^2 := mul_le_mul_of_nonneg_left hd (by positivity)
        _ = (2 * w i * (A - w i)) * (w i * (A - w i)) := by ring
        _ ≤ _ := by
          rw [mul_assoc (A^2 - B)]
          exact mul_le_mul_of_nonneg_right (by linarith only [hd]) hi
    have h := hasSum_le (f := fun i => 2 * (B * w i^2 - (w i^2)^2))
      (g := fun i => (A^2 - B) * (A * w i - w i^2))
      (fun i => by linarith only [row i])
      (((hB.mul_left B).sub hC).mul_left 2)
      (((hA.mul_left A).sub hB).mul_left (A^2 - B))
    linarith only [h]

private theorem log_step {A B C : ℝ} (ha : 0 < A) (hb : 0 < B)
    (hl : B ≤ A^2) (hu : 2 * (B^2 - C) ≤ (A^2 - B)^2) :
    0 ≤ 2*Real.log A - Real.log B ∧
    (2*Real.log A - Real.log B ≤ 1/10 →
      2*Real.log B - Real.log C ≤ 16/25 * (2*Real.log A - Real.log B)^2) := by
  let p := 2*Real.log A - Real.log B
  have hh : A^2 - B ≤ p * A^2 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < B / A^2 by positivity)
    rw [Real.log_div hb.ne' (by positivity), Real.log_pow, Nat.cast_ofNat] at h
    have h' : 1 - p ≤ B / A^2 := by unfold p; linarith
    linarith only [(le_div_iff₀ (by positivity : 0 < A^2)).mp h']
  have hp : 0 ≤ p := nonneg_of_mul_nonneg_left ((sub_nonneg.mpr hl).trans hh) (by positivity)
  refine ⟨hp, fun (h : p ≤ 1/10) => ?_⟩
  have h9 : (9/10)*A^2 ≤ B := by linarith [mul_le_mul_of_nonneg_right h (sq_nonneg A)]
  have he := hu.trans (pow_le_pow_left₀ (sub_nonneg.mpr hl) hh 2)
  have hc : (4/5)*(A^2)^2 ≤ C := by
    linarith only [he, pow_le_pow_left₀ (by positivity) h9 2, sq_nonneg (A^2),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp h 2) (sq_nonneg (A^2))]
  have hc' : 0 < C := lt_of_lt_of_le (by positivity) hc
  have hq : B^2/C ≤ 1 + 16/25*p^2 := by
    apply (div_le_iff₀ hc').mpr
    linarith only [he, mul_le_mul_of_nonneg_left hc (sq_nonneg p), sq_nonneg (p * A^2)]
  have hlog := Real.log_le_sub_one_of_pos (show 0 < B^2/C by positivity)
  rw [Real.log_div (by positivity) hc'.ne', Real.log_pow, Nat.cast_ofNat] at hlog
  change _ ≤ 16/25*p^2
  linarith only [hlog,hq]

/-- Purity bound from three even traces of a common operator. -/
theorem trace_defect {ι : Type*} (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    {A B C : ℝ} (hA : HasSum w A) (hB : HasSum (fun i => (w i)^2) B)
    (hC : HasSum (fun i => ((w i)^2)^2) C)
    (ha : 0 < A) (hb : 0 < B) :
    0 ≤ 2*Real.log A - Real.log B ∧
    (2*Real.log A - Real.log B ≤ 1/10 →
      2*Real.log B - Real.log C ≤ 16/25 * (2*Real.log A - Real.log B)^2) := by
  obtain ⟨hl,hu⟩ := off_diagonal w hw hA hB hC
  exact log_step ha hb hl hu

end CompactSpectral
end Mettapedia.QuantumTheory.YangMills.CompactTransferGap

namespace Mettapedia.QuantumTheory.YangMills.TransferDefect

/-- Excess of the reciprocal of the purity over one. -/
def excess (A B : ℝ) := A^2/B - 1

/-- An inequality for the three partition functions at successive time
doublings with the other sides fixed. -/
structure TraceStep (A B C : ℝ) : Prop where
  pos : 0 < A
  next : 0 < B
  last : 0 < C
  bound : B ≤ A^2
  pairs : 2*(B^2 - C) ≤ (A^2-B)^2

variable {A B C E r t : ℝ}

theorem TraceStep.nonneg (h : TraceStep A B C) : 0 ≤ excess A B :=
  sub_nonneg.mpr ((one_le_div h.next).mpr h.bound)

theorem TraceStep.of_hasSum {ι : Type*} (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hA : HasSum w A) (hB : HasSum (fun i => (w i)^2) B)
    (hC : HasSum (fun i => ((w i)^2)^2) C)
    (ha : 0 < A) (hb : 0 < B) (hc : 0 < C) : TraceStep A B C := by
  obtain ⟨hl,hu⟩ :=
    CompactTransferGap.CompactSpectral.off_diagonal w hw hA hB hC
  exact ⟨ha,hb,hc,hl,hu⟩

end Mettapedia.QuantumTheory.YangMills.TransferDefect

namespace Mettapedia.QuantumTheory.YangMills.CompactTransferGap

open TransferDefect

namespace WilsonCompact

universe u

variable {E : Type u} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  (ν₀ : Measure E) [IsProbabilityMeasure ν₀]

/-- The purity inequalities at finite cutoff for the actual Wilson transfer. -/
theorem wilson_step (d L : ℕ) (ψ : E → ℝ) (hψ : Continuous ψ) (β : ℝ)
    (hclass : ∀ g h, ψ (g * h * g⁻¹) = ψ h) (hinv : ∀ g, ψ g⁻¹ = ψ g)
    (hν : ν₀.map Inv.inv = ν₀) (t : ℕ) (heven : Even (t+3)) :
    let Z := partition ν₀ d L ψ β
    TraceStep (Z t) (Z (2*t+3)) (Z (4*t+9)) := by
  obtain ⟨ι, _, e, _, htr⟩ := even_wilson_trace ν₀ d L ψ hψ β hclass hinv hν
  obtain ⟨k, hk⟩ := heven
  apply TraceStep.of_hasSum (fun i => (e i) ^ (t+3)) _
    (htr t (k-1) (by omega)) _ _ (partition_pos ν₀ d L ψ hψ β t)
    (partition_pos ν₀ d L ψ hψ β (2*t+3)) (partition_pos ν₀ d L ψ hψ β (4*t+9))
  · intro i
    rw [hk, pow_add]
    exact mul_self_nonneg _
  · simp_rw [← pow_mul, show (t+3)*2 = 2*t+3+3 by omega]
    exact htr (2*t+3) (t+2) (by omega)
  · simp_rw [← pow_mul, show (t+3)*2*2 = 4*t+9+3 by omega]
    exact htr (4*t+9) (2*t+5) (by omega)

/-- Cylinder estimate for the actual Wilson measure, with time extents
t + 3, 2(t + 3), and 4(t + 3). The spatial side is L + 3. -/
theorem wilson_defect (d L : ℕ) (ψ : E → ℝ) (hψ : Continuous ψ) (β : ℝ)
    (hclass : ∀ g h, ψ (g * h * g⁻¹) = ψ h) (hinv : ∀ g, ψ g⁻¹ = ψ g)
    (hν : ν₀.map Inv.inv = ν₀) (t : ℕ) (heven : Even (t+3)) :
    let f := fun T => Real.log (partition ν₀ d L ψ β T)
    0 ≤ 2*f t - f (2*t+3) ∧ (2*f t - f (2*t+3) ≤ 1/10 →
      2*f (2*t+3) - f (4*t+9) ≤ 16/25 * (2*f t - f (2*t+3))^2) := by
  have h := wilson_step ν₀ d L ψ hψ β hclass hinv hν t heven
  exact CompactSpectral.log_step h.pos h.next h.bound h.pairs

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

variable {A B C E r t : ℝ}

theorem TraceStep.cross (h : TraceStep A B C) :
    (2 - (excess A B)^2)*B^2 ≤ 2*C := by
  have he : excess A B * B = A^2-B := by
    rw [excess, sub_mul, div_mul_cancel₀ _ h.next.ne', one_mul]
  have hp := h.pairs
  rw [← he] at hp
  linarith only [hp]

/-- At the last corner double time. -/
theorem TraceStep.time (h : TraceStep A B C) (hmax : excess A B ≤ r)
    (ht : t * (2-r^2) ≥ 1) (ht0 : 0 ≤ t) :
    excess B C ≤ t * (excess A B)^2 := by
  have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.nonneg hmax 2) ht0
  have hg : B^2 ≤ 2*t*C := by
    linarith only [mul_le_mul_of_nonneg_left h.cross ht0,
      mul_le_mul_of_nonneg_right ht (sq_nonneg B),
      mul_le_mul_of_nonneg_right hp (sq_nonneg B)]
  rw [excess, sub_le_iff_le_add]
  apply (div_le_iff₀ h.last).mpr
  linarith only [h.cross, mul_le_mul_of_nonneg_left hg (sq_nonneg (excess A B))]

theorem TraceStep.log_time (h : TraceStep A B C) (hmax : excess A B ≤ 2134/10000) :
    2*Real.log B - Real.log C ≤ 512/1000 * (excess A B)^2 := by
  have he := Real.log_le_sub_one_of_pos (show 0 < B^2/C from div_pos (pow_pos h.next 2) h.last)
  rw [Real.log_div (pow_pos h.next 2).ne' h.last.ne', Real.log_pow, Nat.cast_ofNat] at he
  exact he.trans (h.time hmax (by norm_num) (by norm_num))

/-- Exchange the two equal short sides after doubling the first.
The transverse numerator needs just the trivial purity inequality. -/
theorem TraceStep.transverse (h : TraceStep A B C) (he : 0 ≤ E) (heA : E ≤ A^2)
    (hmax : excess A B ≤ r) (ht : t * (2-r^2) ≥ 4+3*r) (ht0 : 0 ≤ t) :
    excess E C ≤ t * excess A B := by
  have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.nonneg hmax 2) ht0
  have hg : (4+3*excess A B)*B^2 ≤ 2*t*C := by
    linarith only [mul_le_mul_of_nonneg_left h.cross ht0,
      mul_le_mul_of_nonneg_right ht (sq_nonneg B),
      mul_le_mul_of_nonneg_right hp (sq_nonneg B),
      mul_le_mul_of_nonneg_right hmax (sq_nonneg B)]
  have hid : (excess A B + 1) * B = A^2 := by
    rw [excess, sub_add_cancel, div_mul_cancel₀ _ h.next.ne']
  have he' := pow_le_pow_left₀ he (heA.trans_eq hid.symm) 2
  rw [excess, sub_le_iff_le_add]
  apply (div_le_iff₀ h.last).mpr
  linarith only [he', h.cross, mul_le_mul_of_nonneg_left hg h.nonneg]

/-- In dimension four let B i be the partition function with i periods
doubled. A i uses a single additional halved period among those still
at the original length. Symmetry identifies the last corner with the
halved cylinder on the new cube. -/
theorem cylinder_step (A B : ℕ → ℝ)
    (law : ∀ i < 4, TraceStep (A i) (B i) (B (i+1)))
    (space : ∀ i < 3, A (i+1) ≤ (A i)^2)
    (seed : excess (A 0) (B 0) ≤ 234/10000) :
    excess (B 3) (B 4) ≤ 426/10 * (excess (A 0) (B 0))^2 ∧
    16*Real.log (B 0) - Real.log (B 4) ≤ 74 * (excess (A 0) (B 0))^2 := by
  have h0 := law 0 (by decide)
  have h1 := law 1 (by decide)
  have h2 := law 2 (by decide)
  have h3 := law 3 (by decide)
  have h01 := h0.transverse h1.pos.le (space 0 (by decide)) seed
    (t := 2036/1000) (by norm_num) (by norm_num)
  have e1 : excess (A 1) (B 1) ≤ 4765/100000 := by linarith only [h01, seed]
  have h12 := h1.transverse h2.pos.le (space 1 (by decide)) e1
    (t := 2074/1000) (by norm_num) (by norm_num)
  have e2 : excess (A 2) (B 2) ≤ 9882/100000 := by linarith only [h12, h01, seed]
  have h23 := h2.transverse h3.pos.le (space 2 (by decide)) e2
    (t := 2159/1000) (by norm_num) (by norm_num)
  have e3 : excess (A 3) (B 3) ≤ 2134/10000 := by linarith only [h23, h12, h01, seed]
  have h34 := h3.time e3 (t := 512/1000) (by norm_num) (by norm_num)
  have hq : excess (A 3) (B 3) ≤ 9117/1000 * excess (A 0) (B 0) := by
    linarith only [h0.nonneg, h01, h12, h23]
  constructor
  · linarith only [h34, pow_le_pow_left₀ h3.nonneg hq 2, sq_nonneg (excess (A 0) (B 0))]
  · have l0 := h0.log_time (by linarith only [seed])
    have l1 := h1.log_time (by linarith only [e1])
    have l2 := h2.log_time (by linarith only [e2])
    have l3 := h3.log_time e3
    have h02 : excess (A 2) (B 2) ≤ 4223/1000 * excess (A 0) (B 0) :=
      by linarith only [h0.nonneg, h01, h12]
    linarith only [l0,l1,l2,l3, pow_le_pow_left₀ h1.nonneg h01 2,
      pow_le_pow_left₀ h2.nonneg h02 2, pow_le_pow_left₀ h3.nonneg hq 2,
      sq_nonneg (excess (A 0) (B 0))]

/-- An iterated cylinder criterion. The hypotheses are on a sequence
of rectangles. No assumption on the four-dimensional defect is made. -/
theorem cylinder_iterate (A B : ℕ → ℕ → ℝ)
    (law : ∀ k, ∀ i < 4, TraceStep (A k i) (B k i) (B k (i+1)))
    (space : ∀ k, ∀ i < 3, A k (i+1) ≤ (A k i)^2)
    (ha : ∀ k, A (k+1) 0 = B k 3) (hb : ∀ k, B (k+1) 0 = B k 4)
    (seed : excess (A 0 0) (B 0 0) ≤ 234/10000) (k : ℕ) :
    426/10 * excess (A k 0) (B k 0) ≤ (99684/100000)^(2^k) ∧
    16*Real.log (B k 0) - Real.log (B k 4) ≤
      74 * ((99684/100000)^(2^k) / (426/10))^2 := by
  have hsmall (n : ℕ) (h : 426/10 * excess (A n 0) (B n 0) ≤ (99684/100000)^(2^n)) :
      excess (A n 0) (B n 0) ≤ 234/10000 := by
    have hu : (99684/100000:ℝ)^(2^n) ≤ 99684/100000 :=
      pow_le_of_le_one (by norm_num) (by norm_num) (by positivity)
    linarith
  have hk : 426/10 * excess (A k 0) (B k 0) ≤ (99684/100000)^(2^k) := by
    induction k with
    | zero => simp only [pow_zero, pow_one]; linarith
    | succ k ih =>
      rw [ha, hb, pow_succ, pow_mul]
      have h := (cylinder_step _ _ (law k) (space k) (hsmall k ih)).1
      have hh := pow_le_pow_left₀ (mul_nonneg (by norm_num)
        (law k 0 (by decide)).nonneg) ih 2
      linarith only [h,hh]
  refine ⟨hk, (cylinder_step _ _ (law k) (space k) (hsmall k hk)).2.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact pow_le_pow_left₀ (law k 0 (by decide)).nonneg
    ((le_div_iff₀ (by norm_num : (0:ℝ) < 426/10)).mpr (by linarith only [hk])) 2

theorem cylinder_eight (A B : ℕ → ℕ → ℝ)
    (law : ∀ k, ∀ i < 4, TraceStep (A k i) (B k i) (B k (i+1)))
    (space : ∀ k, ∀ i < 3, A k (i+1) ≤ (A k i)^2)
    (ha : ∀ k, A (k+1) 0 = B k 3) (hb : ∀ k, B (k+1) 0 = B k 4)
    (seed : excess (A 0 0) (B 0 0) ≤ 234/10000) :
    16*Real.log (B 8 0) - Real.log (B 8 4) ≤ 1/100 := by
  exact (cylinder_iterate A B law space ha hb seed 8).2.trans (by norm_num)

end Mettapedia.QuantumTheory.YangMills.TransferDefect
