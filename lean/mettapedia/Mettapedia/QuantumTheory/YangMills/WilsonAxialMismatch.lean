import Mettapedia.QuantumTheory.YangMills.WilsonAxialBoundary
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Axial mismatch from a flat held field

For a transverse axial field the outgoing mean is the sum of the two
current amplitudes in its longitudinal parity cell. The scalar kinetic
profile is `h + c Δh` from the exact axial Maxwell elimination. With the
outer current amplitudes pinned to one, the fixed-retained equation has
positive outgoing mismatch at any finite distance inside the free slab.
-/

noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical NNReal

namespace Mettapedia.QuantumTheory.YangMills.WilsonAxialMismatch
open StrongCouplingCrossing WilsonDyadicGeometry WilsonAxialBoundary MaxwellRootChartCalibration

variable {n : ℕ}

abbrev Fine (n : ℕ) := ZMod (doubleIndex n + 3)

/-- The other current coordinate in the same parity cell. -/
def mate (z : Fine n) : Fine n := if z.val % 2 = 0 then z + 1 else z - 1

private def other (z : Fine n) : Fine n := if z.val % 2 = 0 then z - 1 else z + 1

lemma mate_mate (z : Fine n) : mate (mate z) = z := by
  by_cases h : z.val % 2 = 0
  · have hh : (z + 1).val % 2 ≠ 0 := by
      rw [MaxwellAveragedBlock.val_add_one_mod_two]
      omega
    simp [mate, h, hh]
  · have hh := MaxwellAveragedBlock.val_add_one_mod_two n (z - 1)
    rw [sub_add_cancel] at hh
    have h' : (z - 1).val % 2 = 0 := by omega
    simp [mate, h, h']

lemma half_mate (z : Fine n) : halfCoordinate n (mate z) = halfCoordinate n z := by
  by_cases h : z.val % 2 = 0
  · simp [mate, h, halfCoordinate_add_one]
  · have hh := MaxwellAveragedBlock.val_add_one_mod_two n (z - 1)
    rw [sub_add_cancel] at hh
    have h' : (z - 1).val % 2 ≠ 1 := by omega
    have hp := halfCoordinate_add_one n (z - 1)
    rw [sub_add_cancel, ite_eq_right h', add_zero] at hp
    simpa [mate, h] using hp.symm

private lemma laplacian_mate (h : Fine n → ℝ) (z : Fine n) :
    laplacian h z = 2 * h z - h (mate z) - h (other z) := by
  by_cases hz : z.val % 2 = 0 <;> simp [laplacian, mate, other, hz]
  ring

/-- The actual translated two-link average on a transverse axial profile. -/
theorem block_axisOne_pair (u : Fine n → ℝ) (l : Link 4 n) :
    MaxwellAveragedBlock.block (axisOne u) l =
      axisOne (fun x => u (doubleCoordinate n x) + u (doubleCoordinate n x + 1)) l := by
  rcases l with ⟨x, μ⟩
  by_cases hμ : μ = 1
  · subst μ
    let b := doubleCoordinate n (x 0)
    have hε (ε : MaxwellAveragedBlock.Cell 4) :
        u (MaxwellAveragedBlock.cellPoint x ε 0) = if ε 0 = 0 then u b else u (b + 1) := by
      change u (b + ((ε 0).val : Fine n)) = _
      have h := Fin.eq_zero_or_eq_succ (ε 0)
      rcases h with h | ⟨i, hi⟩
      · simp [h]
      · have : i = 0 := Fin.eq_zero i
        subst i
        simp [hi]
    have hcard (a : Fin 2) :
        (univ.filter (fun ε : MaxwellAveragedBlock.Cell 4 => ε 0 = a)).card = 8 := by
      fin_cases a <;> decide +kernel
    simp only [MaxwellAveragedBlock.block, axisOne, ite_true, Pi.add_apply,
      show (step (1 : Fin 4) : Site 4 (doubleIndex n)) 0 = 0 by simp [step], add_zero, hε]
    simp_rw [← mul_two, ← Finset.sum_mul]
    rw [Finset.sum_ite]
    rw [show univ.filter (fun ε : MaxwellAveragedBlock.Cell 4 => ¬ ε 0 = 0) =
        univ.filter (fun ε : MaxwellAveragedBlock.Cell 4 => ε 0 = 1) by
      ext ε; simp only [mem_filter, mem_univ, true_and]; omega]
    simp only [sum_const, nsmul_eq_mul, hcard, Nat.cast_ofNat]
    change _ = u b + u (b + 1)
    ring
  · simp [MaxwellAveragedBlock.block, axisOne, hμ]

private def slabStep (c : ℝ) (B : Finset (ZMod (n + 3))) (h : Fine n → ℝ) (z : Fine n) : ℝ :=
  if halfCoordinate n z ∈ B then
    let k := 1 / (2 * (1 + c))
    ((1 - k) * h (mate z) + h (other z)) / (2 + k)
  else (1 + c * (h (z - 1) + h (z + 1))) / (1 + 2 * c)

private lemma axialCoefficient_bounds {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1 / 6) :
    (3 / 7 : ℝ) ≤ 1 / (2 * (1 + c)) ∧ 1 / (2 * (1 + c)) ≤ 1 / 2 := by
  constructor
  · apply (le_div_iff₀ (by positivity)).mpr
    linarith
  · apply (div_le_iff₀ (by positivity)).mpr
    linarith

private lemma slabStep_contracting {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1 / 6)
    (B : Finset (ZMod (n + 3))) : ContractingWith (2 / 3 : ℝ≥0) (slabStep c B) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun f g => ?_⟩
  have hg (z : Fine n) := dist_le_pi_dist f g z
  have hd : 0 ≤ dist f g := dist_nonneg
  simp only [NNReal.coe_div, NNReal.coe_ofNat]
  apply (dist_pi_le_iff (by positivity)).mpr
  intro z
  simp only [slabStep]
  split_ifs with hz
  · let k : ℝ := 1 / (2 * (1 + c))
    have hk : 3 / 7 ≤ k ∧ k ≤ 1 / 2 := axialCoefficient_bounds hc hc'
    have hk0 : 0 ≤ 1 - k := by linarith only [hk.2]
    have hp : 0 < 2 + k := by linarith only [hk.1]
    change dist (((1-k)*f (mate z)+f (other z))/(2+k))
      (((1-k)*g (mate z)+g (other z))/(2+k)) ≤ _
    rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hp, div_le_iff₀ hp]
    rw [show (1-k)*f (mate z)+f (other z)-((1-k)*g (mate z)+g (other z)) =
      (1-k)*(f (mate z)-g (mate z))+(f (other z)-g (other z)) by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul, abs_of_nonneg hk0]
    have h₁ := mul_le_mul_of_nonneg_left (by simpa only [Real.dist_eq] using hg (mate z)) hk0
    have h₂ : |f (other z) - g (other z)| ≤ dist f g := by simpa only [Real.dist_eq] using hg (other z)
    have he := mul_le_mul_of_nonneg_right (show 2-k ≤ (2/3:ℝ)*(2+k) by linarith only [hk.1]) hd
    linarith only [h₁, h₂, he]
  · have hp : 0 < 1 + 2 * c := by positivity
    rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hp, div_le_iff₀ hp]
    rw [show 1+c*(f (z-1)+f (z+1))-(1+c*(g (z-1)+g (z+1))) =
      c*((f (z-1)-g (z-1))+(f (z+1)-g (z+1))) by ring, abs_mul, abs_of_nonneg hc]
    have h₁ : |f (z-1)-g (z-1)| ≤ dist f g := by simpa only [Real.dist_eq] using hg (z-1)
    have h₂ : |f (z+1)-g (z+1)| ≤ dist f g := by simpa only [Real.dist_eq] using hg (z+1)
    apply (mul_le_mul_of_nonneg_left ((abs_add_le ..).trans (add_le_add h₁ h₂)) hc).trans
    have he := mul_le_mul_of_nonneg_right (show 2*c ≤ (2/3:ℝ)*(1+2*c) by linarith) hd
    linarith only [he]

private lemma slabStep_bounds {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1 / 6)
    (B : Finset (ZMod (n + 3))) (h : Fine n → ℝ) (hh : ∀z, 0 ≤ h z ∧ h z ≤ 1) :
    ∀z, 0 ≤ slabStep c B h z ∧ slabStep c B h z ≤ 1 := by
  intro z
  unfold slabStep
  split_ifs
  · let k : ℝ := 1/(2*(1+c))
    have hk : 3/7 ≤ k ∧ k ≤ 1/2 := axialCoefficient_bounds hc hc'
    have hk0 : 0 ≤ 1-k := by linarith only [hk.2]
    have hp : 0 < 2+k := by linarith only [hk.1]
    change 0 ≤ ((1-k)*h (mate z)+h (other z))/(2+k) ∧ _
    constructor
    · exact div_nonneg (add_nonneg (mul_nonneg hk0 (hh _).1) (hh _).1) hp.le
    · rw [div_le_iff₀ hp, one_mul]
      have h₁ := mul_le_mul_of_nonneg_left (hh (mate z)).2 hk0
      linarith only [h₁, (hh (other z)).2, hk.1]
  · have hp : 0 < 1+2*c := by positivity
    constructor
    · exact div_nonneg (add_nonneg zero_le_one (mul_nonneg hc (add_nonneg (hh _).1 (hh _).1))) hp.le
    · rw [div_le_iff₀ hp, one_mul]
      have h₁ := mul_le_mul_of_nonneg_left (add_le_add (hh (z-1)).2 (hh (z+1)).2) hc
      linarith only [h₁]

private lemma exists_slabFixedPoint {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1 / 6)
    (B : Finset (ZMod (n + 3))) :
    ∃ h : Fine n → ℝ, Function.IsFixedPt (slabStep c B) h ∧ ∀z, 0 ≤ h z ∧ h z ≤ 1 := by
  let box := Set.pi Set.univ (fun _ : Fine n => Set.Icc (0 : ℝ) 1)
  have hb : IsClosed box := isClosed_set_pi fun _ _ => isClosed_Icc
  have hm : Set.MapsTo (slabStep c B) box box := fun h hh z _ =>
    slabStep_bounds hc hc' B h (fun i => hh i trivial) z
  have h0 : (0 : Fine n → ℝ) ∈ box := by intro z _; exact ⟨le_rfl, zero_le_one⟩
  have hf := slabStep_contracting hc hc' B
  have hr : ContractingWith (2 / 3 : ℝ≥0) (hm.restrict (slabStep c B) box box) :=
    ⟨hf.1, LipschitzWith.of_dist_le_mul fun x y => hf.2.dist_le_mul x.val y.val⟩
  obtain ⟨h,hh,hfixed,_,_⟩ := ContractingWith.exists_fixedPoint' hb.isComplete hm
    hr h0 (edist_ne_top _ _)
  exact ⟨h,hfixed,fun z => hh z trivial⟩

/-- A flat unit exterior produces a positive mismatch at every interior
coordinate that can reach the exterior in finitely many forward steps.
The lower bound is uniform for all axial elimination coefficients in
`[0,1/6]`, including every finite iteration at width four. -/
theorem exists_axial_mismatch {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1 / 6)
    (B : Finset (ZMod (n + 3))) : ∃ h : Fine n → ℝ,
    let u := coarseProfile c h
    (∀ z, halfCoordinate n z ∉ B → u z = 1) ∧
    (∀ z, halfCoordinate n z ∈ B → laplacian h z + (u z + u (mate z))/2 = 0) ∧
    (∀ z (k : ℕ), halfCoordinate n (z + k) ∉ B →
      (1/2 : ℝ)*(1/5 : ℝ)^k ≤ u z + u (mate z)) := by
  obtain ⟨h, he, hh⟩ := exists_slabFixedPoint hc hc' B
  refine ⟨h, ?_⟩
  dsimp only
  let b := 1/(2*(1+c))
  have hb : 3/7 ≤ b ∧ b ≤ 1/2 := axialCoefficient_bounds hc hc'
  have eq (z : Fine n) := congrFun he.eq z
  have hin (z : Fine n) (hz : halfCoordinate n z ∈ B) :
      laplacian h z + b*(h z+h (mate z)) = 0 := by
    have hz' := eq z
    rw [slabStep, ite_eq_left hz] at hz'
    change ((1-b)*h (mate z)+h (other z))/(2+b)=h z at hz'
    have hr := (div_eq_iff (show 2+b ≠ 0 by linarith only [hb.1])).mp hz'
    rw [laplacian_mate]
    linarith only [hr]
  have hout (z : Fine n) (hz : halfCoordinate n z ∉ B) :
      coarseProfile c h z = 1 := by
    have hz' := eq z
    rw [slabStep, ite_eq_right hz] at hz'
    have hr := (div_eq_iff (show 1+2*c ≠ 0 by positivity)).mp hz'
    unfold coarseProfile laplacian
    linarith only [hr]
  have hp (z : Fine n) (hz : halfCoordinate n z ∈ B) :
      coarseProfile c h z+coarseProfile c h (mate z)=(h z+h (mate z))/(1+c) := by
    have h₁ := hin z hz
    have h₂ := hin (mate z) (by rwa [half_mate])
    rw [mate_mate] at h₂
    have hb' : (1+c)*b=1/2 := by dsimp [b]; field_simp
    apply (eq_div_iff (show 1+c ≠ 0 by positivity)).mpr
    unfold coarseProfile
    rw [show laplacian h z = -b*(h z+h (mate z)) by linarith only [h₁],
      show laplacian h (mate z) = -b*(h (mate z)+h z) by linarith only [h₂]]
    linear_combination -(2*c*(h z+h (mate z)))*hb'
  refine ⟨hout, ?_, ?_⟩
  · intro z hz
    rw [hp z hz]
    have hd : (h z+h (mate z))/(1+c)/2=b*(h z+h (mate z)) := by
      rw [div_div, mul_comm (1+c), div_eq_inv_mul]
      simp only [b, one_div]
    rw [hd]
    exact hin z hz
  · have houtside (z : Fine n) (hz : halfCoordinate n z ∉ B) : 3/4 ≤ h z := by
      have hq := eq z
      rw [slabStep, ite_eq_right hz] at hq
      rw [← hq]
      apply (le_div_iff₀ (by positivity)).mpr
      have hnon := mul_nonneg hc (add_nonneg (hh (z-1)).1 (hh (z+1)).1)
      linarith only [hc', hnon]
    have hstep (z : Fine n) (hz : halfCoordinate n z ∈ B) : (1/5:ℝ)*h (z+1) ≤ h z := by
      have hq := eq z
      rw [slabStep, ite_eq_left hz] at hq
      change ((1-b)*h (mate z)+h (other z))/(2+b)=h z at hq
      rw [← hq]
      apply (le_div_iff₀ (show 0<2+b by linarith only [hb.1])).mpr
      by_cases hw : z.val % 2 = 0
      · simp only [mate,other,hw,ite_true]
        have h₁ := mul_le_mul_of_nonneg_right (show (1/5:ℝ)*(2+b)≤1-b by linarith only [hb.2])
          (hh (z+1)).1
        linarith only [h₁, (hh (z-1)).1]
      · simp only [mate,other,hw,ite_false]
        have h₁ := mul_le_mul_of_nonneg_right (show (1/5:ℝ)*(2+b)≤1 by linarith only [hb.2])
          (hh (z+1)).1
        have h₂ := mul_nonneg (show 0≤1-b by linarith only [hb.2]) (hh (z-1)).1
        linarith only [h₁,h₂]
    have hpath (k : ℕ) (z : Fine n) (hz : halfCoordinate n (z+k) ∉ B) :
        (3/4:ℝ)*(1/5:ℝ)^k ≤ h z := by
      induction k generalizing z with
      | zero => simpa using houtside z (by simpa using hz)
      | succ k ih =>
        by_cases hB : halfCoordinate n z ∈ B
        · have hs : halfCoordinate n ((z+1)+(k:Fine n)) ∉ B := by
            simpa only [Nat.cast_succ, add_assoc, add_comm (1:Fine n)] using hz
          have h₁ := mul_le_mul_of_nonneg_left (ih (z+1) hs) (by norm_num : (0:ℝ)≤1/5)
          calc
            _ = (1/5:ℝ)*((3/4:ℝ)*(1/5:ℝ)^k) := by rw [pow_succ]; ring
            _ ≤ _ := h₁.trans (hstep z hB)
        · have hk : (1/5:ℝ)^(k+1)≤1 := pow_le_one₀ (by norm_num) (by norm_num)
          exact (mul_le_of_le_one_right (by norm_num) hk).trans (houtside z hB)
    intro z k hB
    have hk : (1/5:ℝ)^k≤1 := pow_le_one₀ (by norm_num) (by norm_num)
    by_cases hz : halfCoordinate n z ∈ B
    · rw [hp z hz]
      apply (le_div_iff₀ (by positivity)).mpr
      have h₁ := mul_le_mul_of_nonneg_right (show (1/2:ℝ)*(1+c)≤3/4 by linarith)
        (pow_nonneg (by norm_num : (0:ℝ)≤1/5) k)
      linarith only [h₁, hpath k z hB, (hh (mate z)).1]
    · rw [hout z hz, hout (mate z) (by rwa [half_mate])]
      linarith only [hk]

private lemma pairSum_half (u : Fine n → ℝ) (z : Fine n) :
    u (doubleCoordinate n (halfCoordinate n z)) +
      u (doubleCoordinate n (halfCoordinate n z) + 1) = u z + u (mate z) := by
  let w := doubleCoordinate n (halfCoordinate n z)
  have hw (b : Fin 2) : (w + ((b.val : ℕ) : Fine n)).val = 2*(z.val/2)+b.val := by
    have h := MaxwellAveragedBlock.val_cellPoint (d := 1) (n := n)
      (fun _ => halfCoordinate n z) (fun _ => b) 0
    simpa only [MaxwellAveragedBlock.cellPoint, Pi.add_apply, MaxwellAveragedBlock.cellOffset,
      doubleSite, val_halfCoordinate, w] using h
  have h0 : w.val = 2*(z.val/2) := by simpa using hw 0
  have h1 : (w+1).val = 2*(z.val/2)+1 := by simpa using hw 1
  change u w+u (w+1)=_
  by_cases hz : z.val%2=0
  · have he : z = w := ZMod.val_injective _ (by omega)
    simp only [mate, hz, ite_true, ← he]
  · have he : z = w+1 := ZMod.val_injective _ (by omega)
    simp only [mate, hz, ite_false]
    rw [he, add_sub_cancel_right, add_comm]

private lemma block_axisOne_force (u : Fine n → ℝ) (d : Link 4 (doubleIndex n) → ℝ) :
    4 * (∑ l, MaxwellAveragedBlock.block (axisOne u) l * MaxwellAveragedBlock.block d l) =
      ∑ l, axisOne (fun z => (u z+u (mate z))/2) l*d l := by
  rw [block_pairing, ← mul_assoc, mul_sum]
  apply sum_congr rfl
  rintro ⟨x, μ⟩ _
  rw [block_axisOne_pair, block_axisOne_pair]
  by_cases hμ : μ = 1
  · subst μ
    simp only [axisOne, ite_true, halfLink, Pi.sub_apply,
      show (step (1 : Fin 4) : Site 4 (doubleIndex n)) 0 = 0 by simp [step], sub_zero]
    rw [pairSum_half]
    ring
  · simp [axisOne, halfLink, hμ]

/-- With one incoming integration and one outgoing width-four kernel at
zero retained tangent, the axial stationary profile minimizes over all
older modes and every current variation preserving the specified pins.
Only transverse axial link values need to be held off the slab. -/
theorem twoKernel_axial_minimum (B : Finset (ZMod (n + 3))) (h : Fine n → ℝ)
    (A : Link 4 (doubleIndex (doubleIndex n)) → ℝ) (U : Link 4 (doubleIndex n) → ℝ)
    (hstat : ∀ z, halfCoordinate n z ∈ B →
      laplacian h z + (coarseProfile (1/8) h z+coarseProfile (1/8) h (mate z))/2 = 0)
    (hpin : ∀ l : Link 4 (doubleIndex n), l.2 = 1 → halfCoordinate n (l.1 0) ∉ B →
      U l = coarseProfile (1/8) h (l.1 0)) :
    let c := axisOne (coarseProfile (1/8) h)
    softCost c (axisOne (fineProfile h)) + 4*MaxwellAveragedGap.mass (MaxwellAveragedBlock.block c) ≤
      softCost U A + 4*MaxwellAveragedGap.mass (MaxwellAveragedBlock.block U) := by
  intro c
  let u := coarseProfile (1/8) h
  let d := U-c
  have hu : U = c+d := by unfold d; abel
  have ho : MaxwellAveragedBlock.block U = MaxwellAveragedBlock.block c + MaxwellAveragedBlock.block d := by
    rw [hu, MaxwellAveragedAnchors.block_add]
  have hlead : 2*(∑ l, axisOne (laplacian h) l*d l) +
      8*(∑ l, MaxwellAveragedBlock.block c l * MaxwellAveragedBlock.block d l) = 0 := by
    change 2*_ + 8*(∑ l, MaxwellAveragedBlock.block (axisOne u) l * MaxwellAveragedBlock.block d l) = _
    conv_lhs => arg 2; rw [show (8:ℝ)=2*4 by norm_num, mul_assoc, block_axisOne_force]
    rw [← mul_add, ← sum_add_distrib]
    apply mul_eq_zero_of_right
    apply sum_eq_zero
    rintro ⟨x, μ⟩ _
    by_cases hμ : μ = 1
    · subst μ
      by_cases hx : halfCoordinate n (x 0) ∈ B
      · simp only [axisOne, ite_true, ← add_mul, hstat _ hx, zero_mul, u]
      · have hd : d (x,1) = 0 := by simp [d, c, axisOne, hpin (x,1) rfl hx]
        simp only [hd, mul_zero, add_zero]
    · simp [axisOne, hμ]
  have hA := joint_softCost_tangent_le h U A
  change softCost c (axisOne (fineProfile h)) + 2*(∑ l, axisOne (laplacian h) l*d l) ≤ softCost U A at hA
  rw [ho, mass_add]
  linarith only [hA, hlead, MaxwellAveragedGap.mass_nonneg (MaxwellAveragedBlock.block d)]

end Mettapedia.QuantumTheory.YangMills.WilsonAxialMismatch
