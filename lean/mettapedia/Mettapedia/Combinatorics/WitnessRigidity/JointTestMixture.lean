import Mettapedia.Combinatorics.WitnessRigidity.JointTestSeparation

/-!
# Finite certificates for a possibly infinite collection of tests
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.JointTest
open Finset

variable {I X : Type*} (loss : I → X → ℝ)

/-- A finite nonnegative combination of the allowed tests. -/
def Mix (g : X → ℝ) : Prop :=
  ∃ (s : Finset I) (w : I → ℝ), (∀ i, 0 ≤ w i) ∧
    (∀ i ∉ s, w i = 0) ∧ ∀ x, ∑ i ∈ s, w i * loss i x = g x

namespace Mix

theorem zero : Mix loss 0 := by
  exact ⟨∅, fun _ => 0, fun _ => le_rfl, fun _ _ => rfl, by simp⟩

theorem single (i : I) : Mix loss (loss i) := by
  classical
  refine ⟨{i}, fun j => if i = j then 1 else 0, ?_, ?_, by simp⟩
  · intro j; dsimp; split <;> norm_num
  · intro j hj
    simp [Ne.symm (mt mem_singleton.mpr hj)]

variable {loss} {g h : X → ℝ}

theorem scale (hg : Mix loss g) {a : ℝ} (ha : 0 ≤ a) : Mix loss (a • g) := by
  obtain ⟨s,w,hw,hz,hg⟩ := hg
  refine ⟨s,fun i => a*w i,fun i => mul_nonneg ha (hw i),fun i hi => by simp [hz i hi],?_⟩
  intro x
  simp only [mul_assoc, ← mul_sum,hg, Pi.smul_apply, smul_eq_mul]

theorem add (hg : Mix loss g) (hh : Mix loss h) : Mix loss (g+h) := by
  classical
  obtain ⟨s,w,hw,hz,he⟩ := hg
  obtain ⟨t,v,hv,hy,hf⟩ := hh
  refine ⟨s ∪ t, fun i => w i + v i, fun i => add_nonneg (hw i) (hv i), ?_, ?_⟩
  · intro i hi
    simp only [mem_union, not_or] at hi
    simp [hz i hi.1,hy i hi.2]
  · intro x
    simp only [add_mul, sum_add_distrib, Pi.add_apply]
    rw [← he x, ← hf x]
    congr 1
    · exact (sum_subset subset_union_left (fun i _ hi => by rw [hz i hi,zero_mul])).symm
    · exact (sum_subset subset_union_right (fun i _ hi => by rw [hy i hi,zero_mul])).symm

theorem mean_nonpos [Fintype X] (hg : Mix loss g) (p : X → ℝ)
    (hp : ∀ i, ∑ x, p x * loss i x ≤ 0) : ∑ x, p x * g x ≤ 0 := by
  obtain ⟨s,w,hw,_,he⟩ := hg
  simp_rw [← he, mul_sum]
  rw [sum_comm]
  apply sum_nonpos
  intro i _
  simpa only [mul_sum,mul_left_comm (w i)] using mul_nonpos_of_nonneg_of_nonpos (hw i) (hp i)

end Mix

variable [Fintype X]

structure Law (p : X → ℝ) : Prop where
  nn : ∀ x, 0 ≤ p x
  total : ∑ x, p x = 1

theorem Law.exists_le {p : X → ℝ} (hp : Law p) (g : X → ℝ)
    (h : ∑ x, p x * g x ≤ 0) : ∃ x, g x ≤ 0 := by
  by_contra! hpos
  apply h.not_gt
  apply sum_pos' (fun x _ => mul_nonneg (hp.nn x) (hpos x).le)
  have he : ∃ x, 0 < p x := by
    by_contra! hall
    have hh := sum_nonpos (s := univ) (fun x _ => hall x)
    rw [hp.total] at hh
    exact one_pos.not_ge hh
  obtain ⟨x,hx⟩ := he
  exact ⟨x,mem_univ _,mul_pos hx (hpos x)⟩

/-- All tests hold under one law iff every finite mixture of tests
has some world where it passes. -/
theorem law_iff :
    (∃ p : X → ℝ, Law p ∧ ∀ i, ∑ x, p x * loss i x ≤ 0) ↔
      ∀ g, Mix loss g → ∃ x, g x ≤ 0 := by
  constructor
  · rintro ⟨p,hp,h⟩ g hg
    exact hp.exists_le g (hg.mean_nonpos p h)
  · intro h
    obtain ⟨p,hp,h1,hg⟩ := law_of_separation {g | Mix loss g} (Mix.zero loss)
      (fun _ hf _ hg _ _ ha hb _ => Mix.add (Mix.scale hf ha) (Mix.scale hg hb))
      (fun _ hf _ ha => Mix.scale hf ha) h
    exact ⟨p, ⟨hp,h1⟩, fun i => hg _ (Mix.single loss i)⟩

end Mettapedia.Combinatorics.WitnessRigidity.JointTest
