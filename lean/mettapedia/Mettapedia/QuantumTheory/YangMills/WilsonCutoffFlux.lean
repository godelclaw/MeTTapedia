/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonBianchi
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Real flux under a small plaquette cutoff

Circle-valued link fields have quantized flux on each periodic plane.
When all lifted face angles are smaller than π/3 in absolute value,
the cube identity lifts to a real identity and parallel planes have
equal flux.
-/

open scoped BigOperators
set_option autoImplicit false

namespace Mettapedia.QuantumTheory.YangMills.WilsonCutoffFlux

open WilsonBlockGauge.Periodic

local notation "CircleAngle" => AddCircle (2 * Real.pi)

/-- Real lifts of the oriented plaquette angles of a compact abelian field. -/
def Represents {L : ℕ} (U : Link L → Multiplicative CircleAngle)
    (φ : Site L → Fin 4 → Fin 4 → ℝ) : Prop :=
  ∀ x μ ν, (φ x μ ν : CircleAngle) = (face U x μ ν).toAdd

/-- The small-angle cube identity lifts from the circle to the real line. -/
theorem real_bianchi {L : ℕ} {U : Link L → Multiplicative CircleAngle}
    {φ : Site L → Fin 4 → Fin 4 → ℝ} (hφ : Represents U φ)
    (hsmall : ∀ x μ ν, |φ x μ ν| < Real.pi / 3) (x : Site L) (μ ν ρ : Fin 4) :
    φ (next x ρ) μ ν - φ x μ ν =
      (φ (next x ν) μ ρ - φ x μ ρ) - (φ (next x μ) ν ρ - φ x ν ρ) := by
  let b := φ x μ ν + φ (next x ν) μ ρ + φ x ν ρ -
      φ (next x ρ) μ ν - φ x μ ρ - φ (next x μ) ν ρ
  have h : (b : CircleAngle) = 0 := by
    simp only [b, AddCircle.coe_add, AddCircle.coe_sub]
    rw [hφ x μ ν, hφ (next x ν) μ ρ, hφ x ν ρ,
      hφ (next x ρ) μ ν, hφ x μ ρ, hφ (next x μ) ν ρ]
    have hword := congrArg Multiplicative.toAdd (WilsonBianchi.product_orientedFaces U x μ ν ρ)
    simp only [WilsonBianchi.orientedFaces, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
      List.prod_nil, Matrix.cons_val_zero, Matrix.cons_val_succ, toAdd_one,
      toAdd_mul, toAdd_inv] at hword
    convert hword using 1
    abel
  have hb : |b| < 2 * Real.pi := by
    have h₁ := abs_lt.mp (hsmall x μ ν)
    have h₂ := abs_lt.mp (hsmall (next x ν) μ ρ)
    have h₃ := abs_lt.mp (hsmall x ν ρ)
    have h₄ := abs_lt.mp (hsmall (next x ρ) μ ν)
    have h₅ := abs_lt.mp (hsmall x μ ρ)
    have h₆ := abs_lt.mp (hsmall (next x μ) ν ρ)
    dsimp only [b]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (2 * Real.pi)).mp h
  rw [← hk, zsmul_eq_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hb
  have hkabs : |(k : ℝ)| < 1 := by
    by_contra! hlarge
    have hpos := mul_nonneg (sub_nonneg.mpr hlarge) (show 0 ≤ 2 * Real.pi by positivity)
    nlinarith only [hb, hpos]
  have hk₁ : (-1 : ℤ) < k := by exact_mod_cast (abs_lt.mp hkabs).1
  have hk₂ : k < (1 : ℤ) := by exact_mod_cast (abs_lt.mp hkabs).2
  have hk₀ : k = 0 := by omega
  rw [hk₀, zero_zsmul] at hk
  dsimp only [b] at hk
  linarith

private def planePoint {L : ℕ} (x : Site L) (μ ν : Fin 4) (i j : Fin L) : Site L :=
  Function.update (Function.update x μ i) ν j

/-- Sum over the periodic plane through `x` in the listed directions. -/
def planeSum {L : ℕ} {A : Type*} [AddCommMonoid A]
    (f : Site L → A) (x : Site L) (μ ν : Fin 4) : A :=
  ∑ i : Fin L, ∑ j : Fin L, f (planePoint x μ ν i j)

private theorem nextFin_eq_rotate {L : ℕ} (i : Fin L) :
    WilsonDyadicGeometry.CyclicCells.next (Nat.zero_lt_of_lt i.isLt) i = finRotate L i := by
  cases L with
  | zero => exact Fin.elim0 i
  | succ n =>
      apply Fin.ext
      rw [WilsonDyadicGeometry.CyclicCells.next_val, finRotate_apply]
      simp only [Fin.val_add, Fin.val_one', Nat.add_mod_mod]

private theorem next_planePoint_left {L : ℕ} (x : Site L) {μ ν : Fin 4} (h : μ ≠ ν)
    (i j : Fin L) : next (planePoint x μ ν i j) μ = planePoint x μ ν (finRotate L i) j := by
  funext k
  by_cases hk : k = μ
  · subst k
    simp [next, planePoint, h, nextFin_eq_rotate]
  · by_cases hkv : k = ν
    · subst k
      simp [next, planePoint, h.symm]
    · simp [next, planePoint, hk, hkv]

private theorem next_planePoint_right {L : ℕ} (x : Site L) {μ ν : Fin 4}
    (i j : Fin L) : next (planePoint x μ ν i j) ν = planePoint x μ ν i (finRotate L j) := by
  funext k
  by_cases hk : k = ν
  · subst k
    simp [next, planePoint, nextFin_eq_rotate]
  · simp [next, planePoint, hk]

private theorem planePoint_next_transverse {L : ℕ} (x : Site L) {μ ν ρ : Fin 4}
    (hμ : ρ ≠ μ) (hν : ρ ≠ ν) (i j : Fin L) :
    planePoint (next x ρ) μ ν i j = next (planePoint x μ ν i j) ρ := by
  unfold planePoint next
  simp only [Function.update_of_ne hμ, Function.update_of_ne hν]
  rw [Function.update_comm hμ, Function.update_comm hν]

private theorem planeSum_next_left {L : ℕ} {A : Type*} [AddCommMonoid A]
    (f : Site L → A) (x : Site L) {μ ν : Fin 4} (h : μ ≠ ν) :
    planeSum (fun y ↦ f (next y μ)) x μ ν = planeSum f x μ ν := by
  simp only [planeSum, next_planePoint_left x h]
  exact Equiv.sum_comp (finRotate L) (fun i : Fin L ↦ ∑ j : Fin L, f (planePoint x μ ν i j))

private theorem planeSum_next_right {L : ℕ} {A : Type*} [AddCommMonoid A]
    (f : Site L → A) (x : Site L) (μ ν : Fin 4) :
    planeSum (fun y ↦ f (next y ν)) x μ ν = planeSum f x μ ν := by
  simp only [planeSum, next_planePoint_right x]
  exact Finset.sum_congr rfl fun i _ ↦ Equiv.sum_comp (finRotate L)
    (fun j : Fin L ↦ f (planePoint x μ ν i j))

private theorem planeSum_sub {L : ℕ} {A : Type*} [AddCommGroup A]
    (f g : Site L → A) (x : Site L) (μ ν : Fin 4) :
    planeSum (fun y ↦ f y - g y) x μ ν = planeSum f x μ ν - planeSum g x μ ν := by
  simp only [planeSum, Finset.sum_sub_distrib]

/-- Each plaquette plane has integer flux in units of `2π`. -/
theorem planeFlux_eq_integer {L : ℕ} {U : Link L → Multiplicative CircleAngle}
    {φ : Site L → Fin 4 → Fin 4 → ℝ} (hφ : Represents U φ)
    (x : Site L) {μ ν : Fin 4} (hμν : μ ≠ ν) :
    ∃ k : ℤ, planeSum (fun y ↦ φ y μ ν) x μ ν = (k : ℝ) * (2 * Real.pi) := by
  let a (i : Fin 4) (y : Site L) := (U (y, i)).toAdd
  have hangle (y : Site L) : (φ y μ ν : CircleAngle) =
      (a ν (next y μ) - a ν y) - (a μ (next y ν) - a μ y) := by
    rw [hφ y μ ν]
    simp only [face, toAdd_mul, toAdd_inv, a]
    abel
  have hc : ((planeSum (fun y ↦ φ y μ ν) x μ ν : ℝ) : CircleAngle) = 0 := by
    change (QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 * Real.pi)))
      (planeSum (fun y ↦ φ y μ ν) x μ ν) = 0
    simp only [planeSum, map_sum]
    change planeSum (fun y ↦ (φ y μ ν : CircleAngle)) x μ ν = 0
    simp only [hangle, planeSum_sub, planeSum_next_left (a ν) x hμν,
      planeSum_next_right (a μ) x μ ν, sub_self]
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (2 * Real.pi)).mp hc
  exact ⟨k, by simpa [zsmul_eq_mul] using hk.symm⟩

/-- In the small-angle domain flux is preserved by a transverse step. -/
theorem planeFlux_next_transverse {L : ℕ} {U : Link L → Multiplicative CircleAngle}
    {φ : Site L → Fin 4 → Fin 4 → ℝ} (hφ : Represents U φ)
    (hsmall : ∀ x μ ν, |φ x μ ν| < Real.pi / 3)
    (x : Site L) {μ ν ρ : Fin 4} (hμν : μ ≠ ν) (hρμ : ρ ≠ μ) (hρν : ρ ≠ ν) :
    planeSum (fun y ↦ φ y μ ν) (next x ρ) μ ν = planeSum (fun y ↦ φ y μ ν) x μ ν := by
  have hsum := congrArg (fun f : Site L → ℝ ↦ planeSum f x μ ν)
    (funext fun y ↦ real_bianchi hφ hsmall y μ ν ρ)
  simp only [planeSum_sub, planeSum_next_left (fun y ↦ φ y ν ρ) x hμν,
    planeSum_next_right (fun y ↦ φ y μ ρ) x μ ν, sub_self] at hsum
  have heq := sub_eq_zero.mp hsum
  simpa only [planeSum, planePoint_next_transverse x hρμ hρν] using heq

end Mettapedia.QuantumTheory.YangMills.WilsonCutoffFlux
