import Mettapedia.QuantumTheory.YangMills.MaxwellAveragedBlock
import Mathlib.Analysis.Complex.Basic
/-!
# Averaged Maxwell fields in a constant flat unitary background

A charged field sees a unit complex phase on each link direction. The phases
square under scale-two blocking. The complete-cell comparison has coefficient
one in four dimensions, including the coarse covariant gradients contributed
by common-endpoint connectors. Finite chains retain the same coefficient.
The SU(2) charged-field interpretation is proved in `SU2WilsonAveragedFlat`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace Mettapedia.QuantumTheory.YangMills.MaxwellAveragedBackground
open StrongCouplingCrossing WilsonDyadicGeometry
open MaxwellAveragedBlock (Cell cellPoint patchOffset)

def cellPhase (ζ : Fin 4 → ℂ) (ε : Cell 4) : ℂ := ∏ μ, (ζ μ)^(ε μ).val

def patchPhase (ζ : Fin 4 → ℂ) (μ ν : Fin 4) : Fin 4 → ℂ :=
  ![1,ζ μ,ζ ν,ζ μ*ζ ν]

def gradient {n : ℕ} (ζ : Fin 4 → ℂ) (φ : Site 4 n → ℂ) : Link 4 n → ℂ :=
  fun l => ζ l.2*φ (l.1+step l.2)-φ l.1

def curlAt {n : ℕ} (ζ : Fin 4 → ℂ) (A : Link 4 n → ℂ)
    (x : Site 4 n) (μ ν : Fin 4) : ℂ :=
  A (x,μ)+ζ μ*A (x+step μ,ν)-ζ ν*A (x+step ν,μ)-A (x,ν)

def energy {n : ℕ} (ζ : Fin 4 → ℂ) (A : Link 4 n → ℂ) : ℝ :=
  ∑ p : Plaquette 4 n, ‖curlAt ζ A p.1 p.2.1.1 p.2.1.2‖^2

def block {n : ℕ} (ζ : Fin 4 → ℂ) (A : Link 4 (doubleIndex n) → ℂ) : Link 4 n → ℂ :=
  fun l => (1/16:ℂ)*∑ ε : Cell 4, cellPhase ζ ε*
    (A (cellPoint l.1 ε,l.2)+ζ l.2*A (cellPoint l.1 ε+step l.2,l.2))

lemma norm_cellPhase (ζ : Fin 4 → ℂ) (hζ : ∀ μ, ‖ζ μ‖=1) (ε : Cell 4) :
    ‖cellPhase ζ ε‖=1 := by simp [cellPhase,norm_prod,norm_pow,hζ]

lemma norm_patchPhase (ζ : Fin 4 → ℂ) (hζ : ∀ μ, ‖ζ μ‖=1) (μ ν : Fin 4) (i : Fin 4) :
    ‖patchPhase ζ μ ν i‖=1 := by fin_cases i <;> simp [patchPhase,hζ]

lemma four_curls {n : ℕ} (ζ : Fin 4 → ℂ) (A : Link 4 n → ℂ)
    (x : Site 4 n) (μ ν : Fin 4) :
    (A (x,μ)+ζ μ*A (x+step μ,μ)) +
      (ζ μ)^2*(A (x+step μ+step μ,ν)+ζ ν*A (x+step μ+step μ+step ν,ν)) -
      (ζ ν)^2*(A (x+step ν+step ν,μ)+ζ μ*A (x+step ν+step ν+step μ,μ)) -
      (A (x,ν)+ζ ν*A (x+step ν,ν)) =
      ∑ i : Fin 4, patchPhase ζ μ ν i*curlAt ζ A (x+patchOffset μ ν i) μ ν := by
  rw [Fin.sum_univ_four]
  change _ = (1:ℂ)*curlAt ζ A (x+0) μ ν + ζ μ*curlAt ζ A (x+step μ) μ ν +
    ζ ν*curlAt ζ A (x+step ν) μ ν + (ζ μ*ζ ν)*curlAt ζ A (x+(step μ+step ν)) μ ν
  rw [one_mul]
  have h0 : x+(step μ+step ν)=x+step μ+step ν := by abel
  have h1 : x+step ν+step μ=x+step μ+step ν := by abel
  have h2 : x+step μ+step ν+step μ=x+step μ+step μ+step ν := by abel
  have h3 : x+step μ+step ν+step ν=x+step ν+step ν+step μ := by abel
  simp only [curlAt,add_zero,h0,h1,h2,h3]
  ring

lemma curlAt_block {n : ℕ} (ζ : Fin 4 → ℂ) (A : Link 4 (doubleIndex n) → ℂ)
    (x : Site 4 n) (μ ν : Fin 4) :
    curlAt (fun i => (ζ i)^2) (block ζ A) x μ ν = (1/16:ℂ)*
      ∑ ε : Cell 4, ∑ i : Fin 4, (cellPhase ζ ε*patchPhase ζ μ ν i)*
        curlAt ζ A (cellPoint x ε+patchOffset μ ν i) μ ν := by
  have he (ε : Cell 4) := four_curls ζ A (cellPoint x ε) μ ν
  have hh : (∑ ε : Cell 4, cellPhase ζ ε*
      ((A (cellPoint x ε,μ)+ζ μ*A (cellPoint x ε+step μ,μ)) +
        (ζ μ)^2*(A (cellPoint x ε+step μ+step μ,ν)+ζ ν*A (cellPoint x ε+step μ+step μ+step ν,ν)) -
        (ζ ν)^2*(A (cellPoint x ε+step ν+step ν,μ)+ζ μ*A (cellPoint x ε+step ν+step ν+step μ,μ)) -
        (A (cellPoint x ε,ν)+ζ ν*A (cellPoint x ε+step ν,ν)))) =
      ∑ ε : Cell 4, ∑ i : Fin 4, (cellPhase ζ ε*patchPhase ζ μ ν i)*
        curlAt ζ A (cellPoint x ε+patchOffset μ ν i) μ ν := by
    apply sum_congr rfl
    intro ε _
    rw [he,Finset.mul_sum]
    simp only [mul_assoc]
  rw [←hh]
  simp only [curlAt,block,MaxwellAveragedBlock.cellPoint_step,mul_sum,
    mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    mul_left_comm]

lemma norm_sum_sq_le_card {ι : Type*} [Fintype ι] (f : ι → ℂ) :
    ‖∑ i, f i‖^2 ≤ (Fintype.card ι:ℝ)*(∑ i, ‖f i‖^2) := by
  have hc := sum_mul_sq_le_sq_mul_sq (univ : Finset ι) (fun _ => (1:ℝ)) (fun i => ‖f i‖)
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at hc
  have hn : ‖∑ i, f i‖^2 ≤ (∑ i, ‖f i‖)^2 := by
    gcongr
    exact norm_sum_le _ _
  exact hn.trans hc

lemma curlAt_block_norm_sq_le {n : ℕ} (ζ : Fin 4 → ℂ) (hζ : ∀ μ, ‖ζ μ‖=1)
    (A : Link 4 (doubleIndex n) → ℂ) (x : Site 4 n) (μ ν : Fin 4) :
    ‖curlAt (fun i => (ζ i)^2) (block ζ A) x μ ν‖^2 ≤ (1/4:ℝ)*
      ∑ ε : Cell 4, ∑ i : Fin 4, ‖curlAt ζ A (cellPoint x ε+patchOffset μ ν i) μ ν‖^2 := by
  have h := norm_sum_sq_le_card (fun p : Cell 4 × Fin 4 =>
    (cellPhase ζ p.1*patchPhase ζ μ ν p.2)*curlAt ζ A (cellPoint x p.1+patchOffset μ ν p.2) μ ν)
  norm_num only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_ofNat,Fintype.sum_prod_type,norm_mul,norm_cellPhase ζ hζ,norm_patchPhase ζ hζ,one_mul] at h
  rw [curlAt_block,norm_mul,mul_pow]
  norm_num
  nlinarith

lemma sum_patches {n : ℕ} (f : Site 4 (doubleIndex n) → ℝ) (μ ν : Fin 4) :
    (∑ x : Site 4 n, ∑ ε : Cell 4, ∑ i : Fin 4, f (cellPoint x ε+patchOffset μ ν i)) =
      4*∑ z, f z := by
  calc
    _ = ∑ x : Site 4 n, ∑ i : Fin 4, ∑ ε : Cell 4, f (cellPoint x ε+patchOffset μ ν i) := by
      apply sum_congr rfl
      intro x _
      rw [sum_comm]
    _ = ∑ i : Fin 4, ∑ x : Site 4 n, ∑ ε : Cell 4, f (cellPoint x ε+patchOffset μ ν i) := sum_comm
    _ = ∑ _i : Fin 4, ∑ z, f z := by
      apply sum_congr rfl
      intro i _
      exact MaxwellAveragedBlock.sum_cells_shift f (patchOffset μ ν i)
    _ = _ := by simp

/-- The sharp four-dimensional energy comparison survives every constant
unitary background phase. -/
theorem energy_block_le {n : ℕ} (ζ : Fin 4 → ℂ) (hζ : ∀ μ, ‖ζ μ‖=1)
    (A : Link 4 (doubleIndex n) → ℂ) :
    energy (fun μ => (ζ μ)^2) (block ζ A) ≤ energy ζ A := by
  have hp (μ ν : Fin 4) :
      (∑ x : Site 4 n, ‖curlAt (fun i => (ζ i)^2) (block ζ A) x μ ν‖^2) ≤
        ∑ z : Site 4 (doubleIndex n), ‖curlAt ζ A z μ ν‖^2 := by
    calc
      _ ≤ ∑ x : Site 4 n, (1/4:ℝ)*∑ ε : Cell 4, ∑ i : Fin 4,
          ‖curlAt ζ A (cellPoint x ε+patchOffset μ ν i) μ ν‖^2 :=
        sum_le_sum (fun x _ => curlAt_block_norm_sq_le ζ hζ A x μ ν)
      _ = _ := by
        rw [←mul_sum,sum_patches (fun z => ‖curlAt ζ A z μ ν‖^2) μ ν]
        ring
  unfold energy
  simp only [Fintype.sum_prod_type]
  rw [sum_comm,sum_comm (s := univ) (t := (univ : Finset (Plane 4)))]
  exact sum_le_sum (fun p _ => hp p.1.1 p.1.2)
lemma curlAt_add_gradient {n : ℕ} (ζ : Fin 4 → ℂ) (A : Link 4 n → ℂ)
    (φ : Site 4 n → ℂ) (x : Site 4 n) (μ ν : Fin 4) :
    curlAt ζ (A+gradient ζ φ) x μ ν = curlAt ζ A x μ ν := by
  have h : x+step ν+step μ=x+step μ+step ν := by abel
  simp only [curlAt,gradient,Pi.add_apply,h]
  ring

lemma energy_add_gradient {n : ℕ} (ζ : Fin 4 → ℂ) (A : Link 4 n → ℂ) (φ : Site 4 n → ℂ) :
    energy ζ (A+gradient ζ φ) = energy ζ A := by simp only [energy,curlAt_add_gradient]

/-- Coarse connector corrections are genuine covariant gradients. -/
theorem energy_block_add_gradient_le {n : ℕ} (ζ : Fin 4 → ℂ) (hζ : ∀ μ, ‖ζ μ‖=1)
    (A : Link 4 (doubleIndex n) → ℂ) (φ : Site 4 n → ℂ) :
    energy (fun μ => (ζ μ)^2) (block ζ A+gradient (fun μ => (ζ μ)^2) φ) ≤ energy ζ A := by
  rw [energy_add_gradient]
  exact energy_block_le ζ hζ A

def scaledPhase : ℕ → (Fin 4 → ℂ) → Fin 4 → ℂ
  | 0,ζ => ζ
  | j+1,ζ => scaledPhase j (fun μ => (ζ μ)^2)

lemma scaledPhase_apply (j : ℕ) (ζ : Fin 4 → ℂ) (μ : Fin 4) :
    scaledPhase j ζ μ = (ζ μ)^(2^j) := by
  induction j generalizing ζ with
  | zero => simp [scaledPhase]
  | succ j ih =>
    rw [scaledPhase,ih,←pow_mul]
    congr 1
    rw [pow_succ]
    omega

def iterate (n : ℕ) : (j : ℕ) → (Fin 4 → ℂ) →
    (Link 4 (scaleIndex n j) → ℂ) → Link 4 n → ℂ
  | 0,_ζ,A => A
  | j+1,ζ,A => iterate n j (fun μ => (ζ μ)^2) (block ζ A)

/-- The coefficient one precedes volume, depth and every unitary phase,
including noncentral torus holonomies. -/
theorem energy_iterate_le (n : ℕ) : ∀ (j : ℕ) (ζ : Fin 4 → ℂ),
    (∀ μ, ‖ζ μ‖=1) → ∀ A : Link 4 (scaleIndex n j) → ℂ,
      energy (scaledPhase j ζ) (iterate n j ζ A) ≤ energy ζ A := by
  intro j
  induction j with
  | zero => intro ζ hζ A;exact le_rfl
  | succ j ih =>
    intro ζ hζ A
    have hz : ∀ μ, ‖(ζ μ)^2‖=1 := by intro μ;rw [norm_pow,hζ μ];norm_num
    exact (ih _ hz (block ζ A)).trans (energy_block_le ζ hζ A)

/-- A finite anchored history retains the same sharp comparison. The
background phases square when the lattice scale changes. -/
theorem energy_history_le (n : ℕ) (ζ : ℕ → Fin 4 → ℂ)
    (hζ : ∀ i μ, ‖ζ i μ‖=1) (hscale : ∀ i μ, ζ i μ=(ζ (i+1) μ)^2)
    (A : ∀ i, Link 4 (scaleIndex n i) → ℂ) : ∀ j : ℕ,
    (∀ i, i<j → ∃ φ : Site 4 (scaleIndex n i) → ℂ,
      A i=block (ζ (i+1)) (A (i+1))+gradient (ζ i) φ) →
    energy (ζ 0) (A 0) ≤ energy (ζ j) (A j) := by
  intro j
  induction j with
  | zero => intro _;exact le_rfl
  | succ j ih =>
    intro hA
    obtain ⟨φ,hφ⟩ := hA j (Nat.lt_succ_self j)
    have he := energy_block_add_gradient_le (ζ (j+1)) (hζ (j+1)) (A (j+1)) φ
    have hp : (fun μ => (ζ (j+1) μ)^2)=ζ j := funext (fun μ => (hscale j μ).symm)
    rw [hp,←hφ] at he
    exact (ih (fun i hi => hA i (Nat.lt_succ_of_lt hi))).trans he

end Mettapedia.QuantumTheory.YangMills.MaxwellAveragedBackground
