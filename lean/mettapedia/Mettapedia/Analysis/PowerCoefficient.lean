import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Isolating a coefficient of a power expansion

A positive spectral value has only finitely many larger terms for
a compact positive operator. Once these terms are removed, the limit
can be recovered from any unbounded sequence of samples tending to
infinity. The same argument applies to matrix coefficients.
-/

set_option autoImplicit false
noncomputable section

open Finset Filter Topology

namespace Mettapedia.Analysis

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- At scale b, finitely many larger powers plus a convergent term.
The elements of s are ratios of larger bases to b. -/
def PowerCoefficient (f : ℕ → V) (b : ℝ) (x : V) : Prop :=
  ∃ (s : Finset ℝ) (a : ℝ → V), (∀ t ∈ s, 1 < t) ∧
    Tendsto (fun n : ℕ ↦ (b^n)⁻¹ • f n - ∑ t ∈ s, (t^n) • a t) atTop (𝓝 x)

namespace PowerCoefficient

private theorem leading {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    {s : Finset ℝ} (a : ℝ → V) {t : ℝ} (ht : 1 < t) (h : ∀ u ∈ s, 1 < u ∧ u < t)
    {f : ℕ → V} {x : V}
    (hf : Tendsto (fun n ↦ f n - ∑ u ∈ s, (u^k n) • a u - (t^k n) • a t) atTop (𝓝 x)) :
    Tendsto (fun n ↦ (t⁻¹ ^ k n) • f n) atTop (𝓝 (a t)) := by
  have hp := zero_lt_one.trans ht
  have hz := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (inv_nonneg.mpr hp.le) (inv_lt_one_of_one_lt₀ ht)).comp hk
  have hg (u) (hu : u ∈ s) :
      Tendsto (fun n ↦ ((u/t) ^ k n) • a u) atTop (𝓝 0) := by
    have hu' := h u hu
    have H := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_nonneg (zero_lt_one.trans hu'.1).le hp.le)
      ((div_lt_one hp).mpr (by simpa using hu'.2))).comp hk
    simpa [Function.comp_def] using H.smul_const (a u)
  have he := ((hz.smul hf).add (tendsto_finsetSum s hg)).add
    (tendsto_const_nhds (x := a t) (f := atTop))
  simp only [Function.comp_def, zero_smul, sum_const_zero, add_zero, zero_add] at he
  convert! he using 1
  funext n
  simp only [smul_sub, Finset.smul_sum, smul_smul, ← mul_pow, inv_mul_cancel₀ hp.ne',
    one_pow, one_smul, div_eq_inv_mul]
  abel

private theorem recover {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    (S : Submodule ℝ V) (hS : IsClosed (S : Set V)) (s : Finset ℝ) (a : ℝ → V)
    (hs : ∀ t ∈ s, 1 < t) (f : ℕ → V) (hf : ∀ᶠ n in atTop, f n ∈ S) {x : V}
    (h : Tendsto (fun n ↦ f n - ∑ t ∈ s, (t^k n) • a t) atTop (𝓝 x)) :
    x ∈ S := by
  induction s using Finset.strongInductionOn generalizing f with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h0 | hn
    · simp only [h0, sum_empty, sub_zero] at h
      exact hS.mem_of_tendsto h hf
    let t := s.max' hn
    have ht : t ∈ s := s.max'_mem hn
    have hh (u) (hu : u ∈ s.erase t) : 1 < u ∧ u < t := by
      obtain ⟨hne, hm⟩ := mem_erase.mp hu
      exact ⟨hs u hm, lt_of_le_of_ne (le_max' s u hm) hne⟩
    simp_rw [← sum_erase_add _ _ ht, ← sub_sub] at h
    have ha : a t ∈ S := hS.mem_of_tendsto (leading hk a (hs t ht) hh h)
      (hf.mono fun _ he ↦ S.smul_mem _ he)
    refine ih (s.erase t) (erase_ssubset ht) (fun u hu ↦ (hh u hu).1)
      (fun n ↦ f n - (t^k n) • a t)
      (hf.mono fun _ he ↦ S.sub_mem he (S.smul_mem _ ha)) ?_
    exact h.congr' (Eventually.of_forall fun _ ↦ sub_right_comm ..)

variable {f : ℕ → V} {b : ℝ} {x : V}

/-- Subspace membership along a subsequence passes to the coefficient. -/
theorem mem_of_subsequence (h : PowerCoefficient f b x) (S : Submodule ℝ V)
    (hS : IsClosed (S : Set V)) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    (hf : ∀ᶠ n in atTop, f (k n) ∈ S) : x ∈ S := by
  obtain ⟨s,a,hs,hh⟩ := h
  exact recover hk S hS s a hs (fun n ↦ (b^k n)⁻¹ • f (k n))
    (hf.mono fun _ he ↦ S.smul_mem _ he) (hh.comp hk)

/-- In finite dimensions the span is already closed. -/
theorem mem [FiniteDimensional ℝ V] (h : PowerCoefficient f b x) (S : Submodule ℝ V)
    (hf : ∀ᶠ n in atTop, f n ∈ S) : x ∈ S :=
  h.mem_of_subsequence S S.closed_of_finiteDimensional tendsto_id hf

/-- Faster decay along any sequence tending to infinity kills this term. -/
theorem vanish (h : PowerCoefficient f b x) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    (hf : Tendsto (fun n ↦ (b^k n)⁻¹ • f (k n)) atTop (𝓝 0)) : x = 0 := by
  obtain ⟨s,a,hs,hh⟩ := h
  have H := (hh.comp hk).sub hf
  rw [sub_zero] at H
  have hx : x ∈ (⊥ : Submodule ℝ V) := by
    refine recover hk ⊥ (by simp) s a hs (fun _ ↦ 0) (by simp) ?_
    refine H.congr' (Eventually.of_forall fun n ↦ ?_)
    simp only [Function.comp_apply]
    abel
  exact hx

end PowerCoefficient

end Mettapedia.Analysis
