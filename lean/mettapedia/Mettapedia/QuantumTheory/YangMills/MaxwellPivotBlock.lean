import Mettapedia.QuantumTheory.YangMills.MaxwellAveragedBlock

/-!
# The four-rest-path pivot block

A complete linearization of the pivot plus four-rest-path construction,
including the transverse links in the detours. Counting-sum norms keep the
lattice-volume normalization explicit.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Finset
open scoped Classical
namespace Mettapedia.QuantumTheory.YangMills.MaxwellPivotBlock
open StrongCouplingCrossing WilsonDyadicGeometry WilsonMaxwellBlock MaxwellAveragedBlock

def axis (μ : Fin 4) : Cell 4 := fun i => if i = μ then 1 else 0

def pair (μ ν : Fin 4) : Cell 4 := fun i => if i = μ ∨ i = ν then 1 else 0

def ofCells {n : ℕ} (f : Site 4 n → Cell 4 → Fin 4 → ℝ) :
    Link 4 (doubleIndex n) → ℝ := fun l =>
  f ((cellEquiv 4 n).symm l.1).1 ((cellEquiv 4 n).symm l.1).2 l.2

@[simp] lemma ofCells_cellPoint {n : ℕ} (f : Site 4 n → Cell 4 → Fin 4 → ℝ)
    (x : Site 4 n) (ε : Cell 4) (μ : Fin 4) :
    ofCells f (cellPoint x ε, μ) = f x ε μ := by
  change f ((cellEquiv 4 n).symm ((cellEquiv 4 n) (x, ε))).1
    ((cellEquiv 4 n).symm ((cellEquiv 4 n) (x, ε))).2 μ = _
  rw [Equiv.symm_apply_apply]

/-- The four-rest block in exact cell coordinates. The stencil theorem below
identifies the pivot, straight rest path and three detours. -/
def block {n : ℕ} (A : Link 4 (doubleIndex n) → ℝ) : Link 4 n → ℝ :=
  fun l => A (cellPoint l.1 0, l.2) + (1/4:ℝ) *
    ∑ ν : Fin 4, A (cellPoint (l.1 + step l.2 - step ν) (axis ν), ν) +
    (1/4:ℝ) * ∑ ν : Fin 4, if ν = l.2 then 0 else
      A (cellPoint (l.1 - step ν) (pair l.2 ν), l.2) -
        A (cellPoint (l.1 - step ν) (pair l.2 ν), ν)

lemma doubleSite_sub {n : ℕ} (x y : Site 4 n) :
    doubleSite (x-y) = doubleSite x - doubleSite y := by
  funext i
  exact map_sub _ _ _

lemma cellPoint_zero {n : ℕ} (x : Site 4 n) : cellPoint x 0 = doubleSite x := by
  ext i
  simp [cellPoint, cellOffset]

lemma cellOffset_axis {n : ℕ} (μ : Fin 4) : (cellOffset (axis μ) : Site 4 (doubleIndex n)) = step μ := by
  ext i
  by_cases h : i=μ <;> simp [cellOffset,axis,step,h]

lemma cellOffset_pair {n : ℕ} (μ ν : Fin 4) (h : μ ≠ ν) :
    (cellOffset (pair μ ν) : Site 4 (doubleIndex n)) = step μ + step ν := by
  ext i
  by_cases hi : i=μ
  · subst i; simp [cellOffset,pair,step,h]
  · by_cases hj : i=ν
    · subst i; simp [cellOffset,pair,step,hi]
    · simp [cellOffset,pair,step,hi,hj]

/-- The pivot plus the straight rest and the three negative-transverse detours.
All detour components, including both transverse links, are retained. -/
theorem block_stencil {n : ℕ} (A : Link 4 (doubleIndex n) → ℝ) (x : Site 4 n) (μ : Fin 4) :
    block A (x,μ) = A (doubleSite x,μ) + (1/4:ℝ) *
      ∑ ν : Fin 4, if ν=μ then A (doubleSite x + step μ,μ) else
        -A (doubleSite x + step μ - step ν,ν) +
        A (doubleSite x + step μ - step ν,μ) +
        A (doubleSite x + step μ + step μ - step ν,ν) := by
  simp only [block,cellPoint_zero]
  rw [add_assoc, ← mul_add, ← sum_add_distrib]
  congr 1
  congr 1
  apply sum_congr rfl
  intro ν _
  by_cases h : ν=μ
  · subst ν
    simp [cellPoint,cellOffset_axis]
  · simp only [if_neg h,cellPoint,cellOffset_axis,cellOffset_pair μ ν (Ne.symm h),
      doubleSite_sub,doubleSite_add,doubleSite_step]
    have ha : doubleSite x + (step μ+step μ) - (step ν+step ν) + step ν =
        doubleSite x+step μ+step μ-step ν := by abel
    have hb : doubleSite x - (step ν+step ν) + (step μ+step ν) =
        doubleSite x+step μ-step ν := by abel
    rw [ha,hb]
    ring

/-- The retained gauge potential is the potential on the even anchors. -/
theorem block_gradient {n : ℕ} (φ : Site 4 (doubleIndex n) → ℝ) :
    block (gradient φ) = gradient (fun x : Site 4 n => φ (doubleSite x)) := by
  funext l
  rcases l with ⟨x,μ⟩
  rw [block_stencil]
  have hr (ν : Fin 4) :
      (if ν=μ then gradient φ (doubleSite x+step μ,μ) else
        -gradient φ (doubleSite x+step μ-step ν,ν) +
        gradient φ (doubleSite x+step μ-step ν,μ) +
        gradient φ (doubleSite x+step μ+step μ-step ν,ν)) =
          φ (doubleSite x+step μ+step μ) - φ (doubleSite x+step μ) := by
    by_cases h : ν=μ
    · simp [h,gradient]
    · simp only [if_neg h,gradient,sub_add_cancel]
      have he : doubleSite x+step μ-step ν+step μ =
        doubleSite x+step μ+step μ-step ν := by abel
      rw [he]
      ring
  simp_rw [hr]
  simp [gradient,doubleSite_add,doubleSite_step]
  have he : doubleSite x+(step μ+step μ) = doubleSite x+step μ+step μ := by abel
  rw [he]
  ring

def backwardSum {n : ℕ} (B : Link 4 n → ℝ) : Site 4 n → ℝ :=
  fun x => ∑ ν : Fin 4, B (x - step ν, ν)

def longitudinal {n : ℕ} (B : Link 4 n → ℝ) : Link 4 n → ℝ :=
  fun l => backwardSum B (l.1 + step l.2)

def liftCell {n : ℕ} (B : Link 4 n → ℝ) (x : Site 4 n) (ε : Cell 4) (μ : Fin 4) : ℝ :=
  if ε = 0 then (2/3:ℝ) * B (x,μ) - (1/24:ℝ) * longitudinal B (x,μ)
  else if ε = axis μ then (1/8:ℝ) * longitudinal B (x,μ)
  else (1/6:ℝ) * ∑ ν : Fin 4, if ν = μ then 0 else
    if ε = pair μ ν then B (x + step ν,μ) - B (x + step μ,ν) else 0

def lift {n : ℕ} (B : Link 4 n → ℝ) : Link 4 (doubleIndex n) → ℝ := ofCells (liftCell B)

lemma liftCell_zero {n : ℕ} (B : Link 4 n → ℝ) (x : Site 4 n) (μ : Fin 4) :
    liftCell B x 0 μ = (2/3:ℝ) * B (x,μ) - (1/24:ℝ) * longitudinal B (x,μ) := by
  simp [liftCell]

lemma liftCell_axis {n : ℕ} (B : Link 4 n → ℝ) (x : Site 4 n) (μ : Fin 4) :
    liftCell B x (axis μ) μ = (1/8:ℝ) * longitudinal B (x,μ) := by
  have h : axis μ ≠ 0 := by
    intro h
    have hμ := congrFun h μ
    simp [axis] at hμ
  simp [liftCell, h]

lemma liftCell_pair {n : ℕ} (B : Link 4 n → ℝ) (x : Site 4 n)
    (μ ν : Fin 4) (h : μ ≠ ν) :
    liftCell B x (pair μ ν) μ = (1/6:ℝ) * (B (x + step ν,μ) - B (x + step μ,ν)) := by
  fin_cases μ <;> fin_cases ν <;>
    first | exact (h rfl).elim | simp +decide [liftCell, Fin.sum_univ_four]

lemma longitudinal_sum {n : ℕ} (B : Link 4 n → ℝ) (x : Site 4 n) (μ : Fin 4) :
    (∑ ν : Fin 4, longitudinal B (x + step μ - step ν,ν)) =
      4 * longitudinal B (x,μ) := by
  have he (ν : Fin 4) : x + step μ - step ν + step ν = x + step μ := by abel
  simp [longitudinal, he]

lemma detour_sum {n : ℕ} (B : Link 4 n → ℝ) (x : Site 4 n) (μ : Fin 4) :
    (∑ ν : Fin 4, if ν = μ then 0 else
      B (x,μ) - B (x + step μ - step ν,ν)) =
        4 * B (x,μ) - longitudinal B (x,μ) := by
  have he (ν : Fin 4) :
      (if ν = μ then 0 else B (x,μ) - B (x + step μ - step ν,ν)) =
        B (x,μ) - B (x + step μ - step ν,ν) := by
    by_cases h : ν = μ
    · subst ν; simp
    · simp [h]
  simp_rw [he]
  simp [longitudinal, backwardSum, sum_sub_distrib]

/-- An explicit right inverse whose mass decreases at every scale. -/
theorem block_lift {n : ℕ} (B : Link 4 n → ℝ) : block (lift B) = B := by
  funext l
  rcases l with ⟨x,μ⟩
  simp only [block, lift, ofCells_cellPoint, liftCell_zero, liftCell_axis]
  have hd (ν : Fin 4) :
      (if ν = μ then 0 else liftCell B (x - step ν) (pair μ ν) μ -
        liftCell B (x - step ν) (pair μ ν) ν) =
        (1/3:ℝ) * (if ν = μ then 0 else B (x,μ) - B (x + step μ - step ν,ν)) := by
    by_cases h : ν = μ
    · simp [h]
    · have hp : pair μ ν = pair ν μ := by ext i; simp [pair, or_comm]
      rw [if_neg h, liftCell_pair B _ μ ν (Ne.symm h), hp,
        liftCell_pair B _ ν μ h, if_neg h]
      have he : x - step ν + step μ = x + step μ - step ν := by abel
      simp only [sub_add_cancel, he]
      ring
  simp_rw [hd]
  rw [← mul_sum, longitudinal_sum, ← mul_sum, detour_sum]
  ring


lemma sum_cell_four (f : Cell 4 → ℝ) :
    (∑ ε : Cell 4, f ε) =
      f ![0, 0, 0, 0] +
      f ![0, 0, 0, 1] +
      f ![0, 0, 1, 0] +
      f ![0, 0, 1, 1] +
      f ![0, 1, 0, 0] +
      f ![0, 1, 0, 1] +
      f ![0, 1, 1, 0] +
      f ![0, 1, 1, 1] +
      f ![1, 0, 0, 0] +
      f ![1, 0, 0, 1] +
      f ![1, 0, 1, 0] +
      f ![1, 0, 1, 1] +
      f ![1, 1, 0, 0] +
      f ![1, 1, 0, 1] +
      f ![1, 1, 1, 0] +
      f ![1, 1, 1, 1] := by
  have he : (univ : Finset (Cell 4)) = {![0, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 1, 0], ![0, 0, 1, 1], ![0, 1, 0, 0], ![0, 1, 0, 1], ![0, 1, 1, 0], ![0, 1, 1, 1], ![1, 0, 0, 0], ![1, 0, 0, 1], ![1, 0, 1, 0], ![1, 0, 1, 1], ![1, 1, 0, 0], ![1, 1, 0, 1], ![1, 1, 1, 0], ![1, 1, 1, 1]} := by decide
  rw [he]
  simp +decide
  ring

lemma liftCell_mass {n : ℕ} (B : Link 4 n → ℝ) (x : Site 4 n) (μ : Fin 4) :
    (∑ ε : Cell 4, liftCell B x ε μ ^ 2) =
      ((2/3:ℝ) * B (x,μ) - (1/24:ℝ) * longitudinal B (x,μ)) ^ 2 +
      (1/64:ℝ) * longitudinal B (x,μ) ^ 2 +
      (1/36:ℝ) * ∑ ν : Fin 4, (B (x + step ν,μ) - B (x + step μ,ν)) ^ 2 := by
  rw [sum_cell_four]
  fin_cases μ <;> simp +decide [liftCell, Fin.sum_univ_four] <;> ring

def mass {n : ℕ} (B : Link 4 n → ℝ) : ℝ := ∑ x : Site 4 n, ∑ μ : Fin 4, B (x,μ)^2

def siteMass {n : ℕ} (φ : Site 4 n → ℝ) : ℝ := ∑ x, φ x ^ 2

lemma mass_nonneg {n : ℕ} (B : Link 4 n → ℝ) : 0 ≤ mass B :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

lemma siteMass_nonneg {n : ℕ} (φ : Site 4 n → ℝ) : 0 ≤ siteMass φ :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma sum_shift {n : ℕ} (f : Site 4 n → ℝ) (t : Site 4 n) :
    (∑ x, f (x+t)) = ∑ x, f x := Equiv.sum_comp (Equiv.addRight t) f

lemma sum_shift_pair {n : ℕ} (f g : Site 4 n → ℝ) (t : Site 4 n) :
    (∑ x, f x * g (x+t)) = ∑ x, f (x-t) * g x := by
  have h := sum_shift (fun x => f (x-t) * g x) t
  simpa only [add_sub_cancel_right] using h

lemma sum_mass_longitudinal {n : ℕ} (B : Link 4 n → ℝ) :
    mass (longitudinal B) = 4 * siteMass (backwardSum B) := by
  unfold mass longitudinal
  rw [sum_comm]
  simp_rw [sum_shift (fun x => backwardSum B x ^ 2)]
  simp [siteMass]

lemma sum_mul_longitudinal {n : ℕ} (B : Link 4 n → ℝ) :
    (∑ x : Site 4 n, ∑ μ : Fin 4, B (x,μ) * longitudinal B (x,μ)) =
      siteMass (backwardSum B) := by
  unfold longitudinal
  rw [sum_comm]
  simp_rw [sum_shift_pair (fun x => B (x,_)) (backwardSum B)]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← sum_mul]
  change backwardSum B x * backwardSum B x = _
  ring

lemma sum_reorder {n : ℕ} (f : Site 4 n → Fin 4 → Fin 4 → ℝ) :
    (∑ x, ∑ μ, ∑ ν, f x μ ν) = ∑ μ, ∑ ν, ∑ x, f x μ ν := by
  rw [sum_comm]
  apply sum_congr rfl
  intro μ _
  rw [sum_comm]

lemma sum_cross {n : ℕ} (B : Link 4 n → ℝ) :
    (∑ x : Site 4 n, ∑ μ : Fin 4, ∑ ν : Fin 4,
      B (x + step ν,μ) * B (x + step μ,ν)) = siteMass (backwardSum B) := by
  have hs (μ ν : Fin 4) :
      (∑ x : Site 4 n, B (x + step ν,μ) * B (x + step μ,ν)) =
        ∑ x : Site 4 n, B (x - step μ,μ) * B (x - step ν,ν) := by
    have h := sum_shift (fun x => B (x-step μ,μ) * B (x-step ν,ν)) (step μ+step ν)
    have hμ (x : Site 4 n) : x + (step μ+step ν)-step μ = x+step ν := by abel
    have hν (x : Site 4 n) : x + (step μ+step ν)-step ν = x+step μ := by abel
    simpa only [hμ,hν] using h
  rw [sum_reorder]
  simp_rw [hs]
  rw [← sum_reorder]
  apply sum_congr rfl
  intro x _
  simp_rw [← mul_sum]
  rw [← sum_mul]
  change backwardSum B x * backwardSum B x = _
  ring

lemma sum_difference_sq {n : ℕ} (B : Link 4 n → ℝ) :
    (∑ x : Site 4 n, ∑ μ : Fin 4, ∑ ν : Fin 4,
      (B (x + step ν,μ) - B (x + step μ,ν)) ^ 2) =
        8 * mass B - 2 * siteMass (backwardSum B) := by
  have hfirst : (∑ x : Site 4 n, ∑ μ : Fin 4, ∑ ν : Fin 4,
      B (x+step ν,μ)^2) = 4 * mass B := by
    rw [sum_reorder]
    have hs (μ ν : Fin 4) : (∑ x : Site 4 n, B (x+step ν,μ)^2) = ∑ x, B (x,μ)^2 :=
      sum_shift (fun x => B (x,μ)^2) (step ν)
    simp_rw [hs]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
    rw [sum_comm]
    rfl
  have hsecond : (∑ x : Site 4 n, ∑ μ : Fin 4, ∑ ν : Fin 4,
      B (x+step μ,ν)^2) = 4 * mass B := by
    have h : (∑ x : Site 4 n, ∑ μ : Fin 4, ∑ ν : Fin 4,
      B (x+step μ,ν)^2) = ∑ x : Site 4 n, ∑ ν : Fin 4, ∑ μ : Fin 4,
      B (x+step μ,ν)^2 := by
      apply sum_congr rfl
      intro x _
      rw [sum_comm]
    rw [h]
    exact hfirst
  simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib]
  rw [hfirst,hsecond]
  have hc := sum_cross B
  have he : (∑ x : Site 4 n, ∑ μ : Fin 4, ∑ ν : Fin 4,
      2 * B (x+step ν,μ) * B (x+step μ,ν)) =
        2 * siteMass (backwardSum B) := by
    simp_rw [mul_assoc, ← mul_sum]
    rw [hc]
  rw [he]
  ring

lemma mass_lift {n : ℕ} (B : Link 4 n → ℝ) :
    mass (lift B) = (2/3:ℝ) * mass B - (1/24:ℝ) * siteMass (backwardSum B) := by
  unfold mass
  rw [← sum_cells (fun z => ∑ μ : Fin 4, lift B (z,μ)^2)]
  simp only [lift, ofCells_cellPoint]
  have hl (x : Site 4 n) : (∑ ε : Cell 4, ∑ μ : Fin 4, liftCell B x ε μ ^ 2) =
      ∑ μ : Fin 4, (((2/3:ℝ) * B (x,μ) - (1/24:ℝ) * longitudinal B (x,μ)) ^ 2 +
      (1/64:ℝ) * longitudinal B (x,μ) ^ 2 +
      (1/36:ℝ) * ∑ ν : Fin 4, (B (x + step ν,μ) - B (x + step μ,ν)) ^ 2) := by
    rw [sum_comm]
    exact sum_congr rfl fun μ _ => liftCell_mass B x μ
  simp_rw [hl]
  have hp (x : Site 4 n) (μ : Fin 4) :
      ((2/3:ℝ) * B (x,μ) - (1/24:ℝ) * longitudinal B (x,μ)) ^ 2 +
      (1/64:ℝ) * longitudinal B (x,μ) ^ 2 =
      (4/9:ℝ) * B (x,μ)^2 - (1/18:ℝ) * (B (x,μ)*longitudinal B (x,μ)) +
      (5/288:ℝ) * longitudinal B (x,μ)^2 := by ring
  simp_rw [hp, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [sum_mul_longitudinal, show (∑ x, ∑ μ, longitudinal B (x,μ)^2) =
    4 * siteMass (backwardSum B) from sum_mass_longitudinal B, sum_difference_sq]
  unfold mass
  ring

theorem mass_lift_le {n : ℕ} (B : Link 4 n → ℝ) :
    mass (lift B) ≤ (2/3:ℝ) * mass B := by
  rw [mass_lift]
  have h := siteMass_nonneg (backwardSum B)
  linarith

def iterate (n : ℕ) : (j : ℕ) → (Link 4 (scaleIndex n j) → ℝ) → Link 4 n → ℝ
  | 0,A => A
  | j+1,A => iterate n j (block A)

def iterateLift (n : ℕ) : (j : ℕ) → (Link 4 n → ℝ) → Link 4 (scaleIndex n j) → ℝ
  | 0,B => B
  | j+1,B => lift (iterateLift n j B)

theorem iterate_iterateLift (n : ℕ) : ∀ j (B : Link 4 n → ℝ),
    iterate n j (iterateLift n j B) = B := by
  intro j
  induction j with
  | zero => intro B; rfl
  | succ j ih =>
    intro B
    change iterate n j (block (lift (iterateLift n j B))) = B
    rw [block_lift,ih]

theorem mass_iterateLift_le (n : ℕ) : ∀ j (B : Link 4 n → ℝ),
    mass (iterateLift n j B) ≤ (2/3:ℝ)^j * mass B := by
  intro j
  induction j with
  | zero => intro B; simpa only [iterateLift,pow_zero,one_mul] using (le_refl (mass B))
  | succ j ih =>
    intro B
    change mass (lift (iterateLift n j B)) ≤ _
    calc
      _ ≤ (2/3:ℝ) * mass (iterateLift n j B) := mass_lift_le _
      _ ≤ (2/3:ℝ) * ((2/3:ℝ)^j * mass B) :=
        mul_le_mul_of_nonneg_left (ih B) (by norm_num)
      _ = _ := by rw [pow_succ]; ring

lemma energy_le_mass {n : ℕ} (A : Link 4 (doubleIndex n) → ℝ) :
    energy A ≤ 256 * mass A := by
  have h := Spatial.curlEnergy_le (WithLp.toLp 2 A : LinkSpace n)
  rw [EuclideanSpace.real_norm_sq_eq] at h
  simpa only [curlEnergy, energy, mass, Fintype.sum_prod_type] using h

/-- A uniform cheap lift for every coarse field; the geometric factor comes
from the explicit right inverse, not sampled Fourier eigenvalues. -/
theorem energy_iterateLift_le (n j : ℕ) (B : Link 4 n → ℝ) :
    energy (iterateLift n (j+1) B) ≤ 256 * (2/3:ℝ)^(j+1) * mass B := by
  calc
    _ ≤ 256 * mass (iterateLift n (j+1) B) := energy_le_mass _
    _ ≤ 256 * ((2/3:ℝ)^(j+1) * mass B) :=
      mul_le_mul_of_nonneg_left (mass_iterateLift_le n (j+1) B) (by norm_num)
    _ = _ := by ring

def generatedEnergy (n j : ℕ) (B : Link 4 n → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ A : Link 4 (scaleIndex n j) → ℝ, ∃ φ : Site 4 n → ℝ,
    iterate n j A = B + gradient φ ∧ r = energy A}

lemma generatedEnergy_le_lift (n j : ℕ) (B : Link 4 n → ℝ) :
    generatedEnergy n j B ≤ energy (iterateLift n j B) := by
  apply csInf_le
  · exact ⟨0, fun _ hr => by rcases hr with ⟨A,φ,hA,rfl⟩; exact energy_nonneg A⟩
  · refine ⟨iterateLift n j B,0,?_,rfl⟩
    have hz : gradient (0 : Site 4 n → ℝ) = 0 := by funext l; simp [gradient]
    rw [hz,add_zero,iterate_iterateLift]

theorem generatedEnergy_le (n j : ℕ) (B : Link 4 n → ℝ) :
    generatedEnergy n (j+1) B ≤ 256 * (2/3:ℝ)^(j+1) * mass B :=
  (generatedEnergy_le_lift n (j+1) B).trans (energy_iterateLift_le n j B)

/-- Every coarse field of positive Maxwell energy rules out a positive
comparison coefficient uniform in depth. The witness volume can be fixed. -/
theorem not_uniform_coercivity {n : ℕ} (B : Link 4 n → ℝ) (hB : 0 < energy B) :
    ¬∃ κ : ℝ, 0 < κ ∧ ∀ j : ℕ, κ * energy B ≤ generatedEnergy n (j+1) B := by
  rintro ⟨κ,hκ,h⟩
  have ht : Filter.Tendsto (fun j : ℕ => 256 * (2/3:ℝ)^(j+1) * mass B)
      Filter.atTop (nhds 0) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤2/3)
      (by norm_num : (2/3:ℝ)<1)
    have he : (fun j : ℕ => 256 * (2/3:ℝ)^(j+1) * mass B) =
        fun j : ℕ => (256 * (2/3:ℝ) * mass B) * (2/3:ℝ)^j := by
      funext j; rw [pow_succ]; ring
    rw [he]
    simpa using hp.const_mul (256 * (2/3:ℝ) * mass B)
  have hz : κ * energy B ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds ht
    (Filter.Eventually.of_forall fun j => (h j).trans (generatedEnergy_le n j B))
  exact (not_le_of_gt (mul_pos hκ hB)) hz

lemma energy_pos_of_curl_ne {n : ℕ} (B : Link 4 n → ℝ) (p : Plaquette 4 n)
    (h : curl B p ≠ 0) : 0 < energy B := by
  exact sum_pos' (fun q _ => sq_nonneg (curl B q))
    ⟨p,mem_univ p,sq_pos_of_ne_zero h⟩

attribute [local irreducible] MaxwellAveragedBlock.energy

/-- A concrete nonzero-curvature field on the fixed side-six torus. -/
theorem oddProfile_energy_pos : 0 < energy (axialField (PathBlock.oddProfile 1)) := by
  let p : Plaquette 4 3 := (0, ⟨(0,1), by decide⟩)
  refine energy_pos_of_curl_ne (axialField (PathBlock.oddProfile 1)) p ?_
  change curlAt (axialField (PathBlock.oddProfile 1)) 0 0 1 ≠ 0
  rw [PathBlock.curl_oddProfile]
  norm_num

theorem not_uniform_oddProfile_coercivity :
    ¬∃ κ : ℝ, 0 < κ ∧ ∀ j : ℕ,
      κ * energy (axialField (PathBlock.oddProfile 1)) ≤
        generatedEnergy 3 (j+1) (axialField (PathBlock.oddProfile 1)) :=
  not_uniform_coercivity (axialField (PathBlock.oddProfile 1)) oddProfile_energy_pos

end Mettapedia.QuantumTheory.YangMills.MaxwellPivotBlock
