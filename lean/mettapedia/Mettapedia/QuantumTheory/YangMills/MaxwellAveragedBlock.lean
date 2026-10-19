import Mettapedia.QuantumTheory.YangMills.WilsonMaxwellBlock

/-!
# Full-cell averaging of the Maxwell field

The fields are link angles on four-dimensional periodic lattices. Every
two-link path is averaged over the complete sixteen-site cell. The coarse
curl is an average of elementary fine curls. All norms and energies use
counting sums, so the change of lattice scale remains explicit.

This is a linear Gaussian construction at the trivial background. It does
not assert a nonlinear Wilson estimate or weak-to-strong entrance.
-/

set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.MaxwellAveragedBlock
open StrongCouplingCrossing WilsonDyadicGeometry WilsonMaxwellBlock

abbrev Cell (d : ℕ) := Fin d → Fin 2

def cellOffset {d n : ℕ} (ε : Cell d) : Site d (doubleIndex n) :=
  fun i => ((ε i).val : ZMod (doubleIndex n + 3))

def cellPoint {d n : ℕ} (x : Site d n) (ε : Cell d) : Site d (doubleIndex n) :=
  doubleSite x + cellOffset ε

lemma val_cellPoint {d n : ℕ} (x : Site d n) (ε : Cell d) (i : Fin d) :
    (cellPoint x ε i).val = 2 * (x i).val + (ε i).val := by
  change (doubleCoordinate n (x i) + ((ε i).val : ZMod (doubleIndex n + 3))).val = _
  rw [ZMod.val_add, val_doubleCoordinate, ZMod.val_natCast]
  have hx := (x i).val_lt
  have he := (ε i).isLt
  have hε : (ε i).val < doubleIndex n + 3 := by dsimp [doubleIndex]; omega
  rw [Nat.mod_eq_of_lt hε, Nat.mod_eq_of_lt (by dsimp [doubleIndex]; omega)]

lemma cellPoint_bijective (d n : ℕ) :
    Function.Bijective (fun p : Site d n × Cell d => cellPoint p.1 p.2) := by
  constructor
  · rintro ⟨x, ε⟩ ⟨y, δ⟩ h
    have hv (i : Fin d) := congrArg ZMod.val (congrFun h i)
    simp only [val_cellPoint] at hv
    have hx : x = y := by
      funext i
      apply ZMod.val_injective
      have hi := hv i
      have hε := (ε i).isLt
      have hδ := (δ i).isLt
      omega
    have he : ε = δ := by
      funext i
      apply Fin.ext
      have hi := hv i
      have hε := (ε i).isLt
      have hδ := (δ i).isLt
      omega
    exact Prod.ext hx he
  · intro z
    let x : Site d n := fun i => halfCoordinate n (z i)
    let ε : Cell d := fun i => ⟨(z i).val % 2, Nat.mod_lt _ (by decide)⟩
    refine ⟨(x, ε), ?_⟩
    funext i
    apply ZMod.val_injective
    rw [val_cellPoint]
    dsimp [x, ε]
    rw [val_halfCoordinate]
    omega

def cellEquiv (d n : ℕ) : Site d n × Cell d ≃ Site d (doubleIndex n) :=
  Equiv.ofBijective _ (cellPoint_bijective d n)

lemma sum_cells {d n : ℕ} {M : Type*} [AddCommMonoid M]
    (f : Site d (doubleIndex n) → M) :
    (∑ x : Site d n, ∑ ε : Cell d, f (cellPoint x ε)) = ∑ z, f z := by
  have h := (cellEquiv d n).sum_comp f
  change (∑ p : Site d n × Cell d, f (cellPoint p.1 p.2)) = _ at h
  simpa only [Fintype.sum_prod_type] using h

lemma sum_cells_shift {d n : ℕ} {M : Type*} [AddCommMonoid M]
    (f : Site d (doubleIndex n) → M) (t : Site d (doubleIndex n)) :
    (∑ x : Site d n, ∑ ε : Cell d, f (cellPoint x ε + t)) = ∑ z, f z := by
  calc
    _ = ∑ z, f (z + t) := sum_cells (fun z => f (z + t))
    _ = ∑ z, f z := Equiv.sum_comp (Equiv.addRight t) f

lemma cellPoint_step {d n : ℕ} (x : Site d n) (ε : Cell d) (μ : Fin d) :
    cellPoint (x + step μ) ε = cellPoint x ε + step μ + step μ := by
  simp only [cellPoint, doubleSite_add, doubleSite_step]
  abel

/-- The positive-orientation Maxwell energy, without a lattice-volume normalization. -/
def energy {n : ℕ} (A : Link 4 n → ℝ) : ℝ := ∑ p : Plaquette 4 n, curl A p ^ 2

lemma energy_nonneg {n : ℕ} (A : Link 4 n → ℝ) : 0 ≤ energy A :=
  sum_nonneg fun _ _ => sq_nonneg _

/-- Complete-cell translation average of the two-link path. -/
def block {n : ℕ} (A : Link 4 (doubleIndex n) → ℝ) : Link 4 n → ℝ :=
  fun l => (1 / 16 : ℝ) * ∑ ε : Cell 4,
    (A (cellPoint l.1 ε, l.2) + A (cellPoint l.1 ε + step l.2, l.2))

def patchOffset {n : ℕ} (μ ν : Fin 4) (i : Fin 4) : Site 4 n :=
  ![0, step μ, step ν, step μ + step ν] i

lemma four_curls {n : ℕ} (A : Link 4 n → ℝ) (x : Site 4 n) (μ ν : Fin 4) :
    (A (x, μ) + A (x + step μ, μ)) +
      (A (x + step μ + step μ, ν) + A (x + step μ + step μ + step ν, ν)) -
      (A (x + step ν + step ν, μ) + A (x + step ν + step ν + step μ, μ)) -
      (A (x, ν) + A (x + step ν, ν)) =
      ∑ i : Fin 4, curlAt A (x + patchOffset μ ν i) μ ν := by
  rw [Fin.sum_univ_four]
  change _ = curlAt A (x + 0) μ ν + curlAt A (x + step μ) μ ν +
    curlAt A (x + step ν) μ ν + curlAt A (x + (step μ + step ν)) μ ν
  have h0 : x + (step μ + step ν) = x + step μ + step ν := by abel
  have h1 : x + step ν + step μ = x + step μ + step ν := by abel
  have h2 : x + step μ + step ν + step μ = x + step μ + step μ + step ν := by abel
  have h3 : x + step μ + step ν + step ν = x + step ν + step ν + step μ := by abel
  simp only [curlAt, add_zero, h0, h1, h2, h3]
  ring

lemma curlAt_block {n : ℕ} (A : Link 4 (doubleIndex n) → ℝ)
    (x : Site 4 n) (μ ν : Fin 4) :
    curlAt (block A) x μ ν = (1 / 16 : ℝ) *
      ∑ ε : Cell 4, ∑ i : Fin 4, curlAt A (cellPoint x ε + patchOffset μ ν i) μ ν := by
  simp only [curlAt, block, cellPoint_step]
  rw [← mul_add, ← mul_sub, ← mul_sub, ← sum_add_distrib, ← sum_sub_distrib,
    ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro ε _
  exact four_curls A (cellPoint x ε) μ ν

lemma curlAt_block_sq_le {n : ℕ} (A : Link 4 (doubleIndex n) → ℝ)
    (x : Site 4 n) (μ ν : Fin 4) :
    curlAt (block A) x μ ν ^ 2 ≤ (1 / 4 : ℝ) *
      ∑ ε : Cell 4, ∑ i : Fin 4, curlAt A (cellPoint x ε + patchOffset μ ν i) μ ν ^ 2 := by
  let f : Cell 4 × Fin 4 → ℝ :=
    fun p => curlAt A (cellPoint x p.1 + patchOffset μ ν p.2) μ ν
  have h := sq_sum_le_card_mul_sum_sq (s := univ) (f := f)
  have hc : Fintype.card (Cell 4 × Fin 4) = 64 := by norm_num [Cell]
  rw [Finset.card_univ, hc] at h
  norm_num only [Nat.cast_ofNat] at h
  simp only [Fintype.sum_prod_type, f] at h
  rw [curlAt_block]
  nlinarith

lemma sum_patch_squares {n : ℕ} (A : Link 4 (doubleIndex n) → ℝ) (μ ν : Fin 4) :
    (∑ x : Site 4 n, ∑ ε : Cell 4, ∑ i : Fin 4,
      curlAt A (cellPoint x ε + patchOffset μ ν i) μ ν ^ 2) =
      4 * ∑ z : Site 4 (doubleIndex n), curlAt A z μ ν ^ 2 := by
  calc
    _ = ∑ x : Site 4 n, ∑ i : Fin 4, ∑ ε : Cell 4,
        curlAt A (cellPoint x ε + patchOffset μ ν i) μ ν ^ 2 := by
      apply sum_congr rfl
      intro x _
      rw [sum_comm]
    _ = ∑ i : Fin 4, ∑ x : Site 4 n, ∑ ε : Cell 4,
        curlAt A (cellPoint x ε + patchOffset μ ν i) μ ν ^ 2 := sum_comm
    _ = ∑ _i : Fin 4, ∑ z : Site 4 (doubleIndex n), curlAt A z μ ν ^ 2 := by
      apply sum_congr rfl
      intro i _
      exact sum_cells_shift (fun z => curlAt A z μ ν ^ 2) (patchOffset μ ν i)
    _ = _ := by simp

/-- In dimension four the geometric counting factors cancel exactly.
The constant is one, before volume and the field. -/
theorem energy_block_le {n : ℕ} (A : Link 4 (doubleIndex n) → ℝ) :
    energy (block A) ≤ energy A := by
  have hp (μ ν : Fin 4) :
      (∑ x : Site 4 n, curlAt (block A) x μ ν ^ 2) ≤
        ∑ z : Site 4 (doubleIndex n), curlAt A z μ ν ^ 2 := by
    calc
      _ ≤ ∑ x : Site 4 n, (1 / 4 : ℝ) * ∑ ε : Cell 4, ∑ i : Fin 4,
          curlAt A (cellPoint x ε + patchOffset μ ν i) μ ν ^ 2 :=
        sum_le_sum fun x _ => curlAt_block_sq_le A x μ ν
      _ = ∑ z : Site 4 (doubleIndex n), curlAt A z μ ν ^ 2 := by
        rw [← mul_sum, sum_patch_squares]
        ring
  unfold energy
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  change (∑ x : Site 4 n, ∑ p : Plane 4, curlAt (block A) x p.1.1 p.1.2 ^ 2) ≤
    ∑ x : Site 4 (doubleIndex n), ∑ p : Plane 4, curlAt A x p.1.1 p.1.2 ^ 2
  rw [sum_comm, sum_comm (s := univ) (t := (univ : Finset (Plane 4)))]
  exact sum_le_sum fun p _ => hp p.1.1 p.1.2

/-- Successive complete-cell eliminations, with their actual changing lattices. -/
def iterate (n : ℕ) : (j : ℕ) → (Link 4 (scaleIndex n j) → ℝ) → Link 4 n → ℝ
  | 0, A => A
  | j + 1, A => iterate n j (block A)

/-- Uniform Maxwell stiffness at every finite blocking depth. -/
theorem energy_iterate_le (n : ℕ) : ∀ j (A : Link 4 (scaleIndex n j) → ℝ),
    energy (iterate n j A) ≤ energy A := by
  intro j
  induction j with
  | zero => intro A; exact le_rfl
  | succ j ih =>
    intro A
    exact (ih (block A)).trans (energy_block_le A)

def siteAverage {n : ℕ} (φ : Site 4 (doubleIndex n) → ℝ) : Site 4 n → ℝ :=
  fun x => (1 / 16 : ℝ) * ∑ ε : Cell 4, φ (cellPoint x ε)

/-- Gauge potentials are averaged over the same complete cell. -/
theorem block_gradient {n : ℕ} (φ : Site 4 (doubleIndex n) → ℝ) :
    block (gradient φ) = gradient (siteAverage φ) := by
  funext l
  rcases l with ⟨x, μ⟩
  simp only [block, gradient, siteAverage, cellPoint_step]
  rw [← mul_sub, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro ε _
  abel

def iterateSite (n : ℕ) : (j : ℕ) → (Site 4 (scaleIndex n j) → ℝ) → Site 4 n → ℝ
  | 0, φ => φ
  | j + 1, φ => iterateSite n j (siteAverage φ)

theorem iterate_gradient (n : ℕ) : ∀ j (φ : Site 4 (scaleIndex n j) → ℝ),
    iterate n j (gradient φ) = gradient (iterateSite n j φ) := by
  intro j
  induction j with
  | zero => intro φ; rfl
  | succ j ih =>
    intro φ
    dsimp only [scaleIndex] at φ
    change iterate n j (block (gradient φ)) = _
    rw [block_gradient, ih]
    rfl

lemma halfLink_cellPoint {n : ℕ} (x : Site 4 n) (ε : Cell 4) (μ : Fin 4) :
    halfLink (cellPoint x ε, μ) = (x, μ) := by
  apply Prod.ext
  · funext i
    apply ZMod.val_injective
    change (halfCoordinate n (cellPoint x ε i)).val = (x i).val
    rw [val_halfCoordinate, val_cellPoint]
    have hε := (ε i).isLt
    omega
  · rfl

lemma val_add_one_mod_two (n : ℕ) (z : ZMod (doubleIndex n + 3)) :
    (z + 1).val % 2 = (z.val + 1) % 2 := by
  rw [ZMod.val_add, ZMod.val_one_eq_one_mod,
    Nat.mod_eq_of_lt (by dsimp [doubleIndex]; omega : 1 < doubleIndex n + 3)]
  exact Nat.mod_mod_of_dvd _ ⟨n + 3, by dsimp [doubleIndex]; omega⟩

/-- A concrete right inverse, supported on links odd in their own direction. -/
def lift {n : ℕ} (B : Link 4 n → ℝ) : Link 4 (doubleIndex n) → ℝ :=
  fun l => if (l.1 l.2).val % 2 = 1 then B (halfLink l) else 0

lemma lift_cell_pair {n : ℕ} (B : Link 4 n → ℝ) (x : Site 4 n) (ε : Cell 4)
    (μ : Fin 4) :
    lift B (cellPoint x ε, μ) + lift B (cellPoint x ε + step μ, μ) = B (x, μ) := by
  have hp : (cellPoint x ε μ).val % 2 = (ε μ).val := by
    rw [val_cellPoint]
    have hε := (ε μ).isLt
    omega
  have hnext : ((cellPoint x ε + step μ : Site 4 (doubleIndex n)) μ).val % 2 =
      ((ε μ).val + 1) % 2 := by
    simp only [Pi.add_apply, step, ite_true]
    rw [val_add_one_mod_two, val_cellPoint]
    omega
  simp only [Pi.add_apply] at hnext
  by_cases he : (ε μ).val = 0
  · have hh : halfLink (cellPoint x ε + step μ, μ) = (x, μ) := by
      apply Prod.ext
      · funext i
        change halfCoordinate n ((cellPoint x ε + step μ : Site 4 (doubleIndex n)) i) = x i
        by_cases hi : i = μ
        · subst i
          simp only [Pi.add_apply, step, ite_true, halfCoordinate_add_one, hp, he]
          have h := congrArg (fun l : Link 4 n => l.1 μ) (halfLink_cellPoint x ε μ)
          simpa only [halfLink, add_zero, ite_false, zero_ne_one] using h
        · simp only [Pi.add_apply, step, hi, ite_false, add_zero]
          exact congrArg (fun l : Link 4 n => l.1 i) (halfLink_cellPoint x ε μ)
      · rfl
    simp [lift, hp, hnext, he, hh]
  · have he1 : (ε μ).val = 1 := by have hε := (ε μ).isLt; omega
    simp [lift, hp, hnext, he1, halfLink_cellPoint]

theorem block_lift {n : ℕ} (B : Link 4 n → ℝ) : block (lift B) = B := by
  funext l
  rcases l with ⟨x, μ⟩
  simp only [block, lift_cell_pair]
  norm_num [Cell]
  ring

def iterateLift (n : ℕ) : (j : ℕ) → (Link 4 n → ℝ) → Link 4 (scaleIndex n j) → ℝ
  | 0, B => B
  | j + 1, B => lift (iterateLift n j B)

theorem iterate_iterateLift (n : ℕ) : ∀ j (B : Link 4 n → ℝ),
    iterate n j (iterateLift n j B) = B := by
  intro j
  induction j with
  | zero => intro B; rfl
  | succ j ih =>
    intro B
    change iterate n j (block (lift (iterateLift n j B))) = B
    rw [block_lift, ih]

theorem iterate_surjective (n j : ℕ) : Function.Surjective (iterate n j) :=
  fun B => ⟨iterateLift n j B, iterate_iterateLift n j B⟩

lemma energy_add_gradient {n : ℕ} (A : Link 4 n → ℝ) (φ : Site 4 n → ℝ) :
    energy (A + gradient φ) = energy A := by
  apply sum_congr rfl
  intro p _
  congr 1
  have h := curlAt_gradient φ p.1 p.2.1.1 p.2.1.2
  change curlAt (A + gradient φ) p.1 p.2.1.1 p.2.1.2 =
    curlAt A p.1 p.2.1.1 p.2.1.2
  simp only [curlAt, Pi.add_apply] at h ⊢
  linarith

/-- The generated quadratic energy on the coarse gauge class. Its fiber is
nonempty for every coarse field, as witnessed by `iterateLift`. -/
def generatedEnergy (n j : ℕ) (B : Link 4 n → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ A : Link 4 (scaleIndex n j) → ℝ, ∃ φ : Site 4 n → ℝ,
    iterate n j A = B + gradient φ ∧ r = energy A}

/-- The generated Maxwell energy dominates the coarse Maxwell energy with
constant one, uniformly in every torus volume and every finite depth. -/
theorem energy_le_generatedEnergy (n j : ℕ) (B : Link 4 n → ℝ) :
    energy B ≤ generatedEnergy n j B := by
  apply le_csInf
  · refine ⟨energy (iterateLift n j B), iterateLift n j B, 0, ?_, rfl⟩
    have hzero : gradient (0 : Site 4 n → ℝ) = 0 := by
      funext l
      simp [gradient]
    rw [hzero, add_zero]
    exact iterate_iterateLift n j B
  · rintro r ⟨A, φ, hA, rfl⟩
    have h := energy_iterate_le n j A
    rw [hA, energy_add_gradient] at h
    exact h

end Mettapedia.QuantumTheory.YangMills.MaxwellAveragedBlock
