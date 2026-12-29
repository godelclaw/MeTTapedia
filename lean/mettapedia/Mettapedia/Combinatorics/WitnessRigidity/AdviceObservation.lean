import Mettapedia.Combinatorics.WitnessRigidity.AdviceEnsemble

/-!
# Choosing a template before observing the input
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AdviceChannel
open Finset CrossRead CrossMass SkipLaw SkipTrace SkipProgram PercentRead
open scoped Classical

noncomputable section

variable {X Z Ω : Type*} [Fintype X] [Fintype Z] [Fintype Ω]
variable {μ : X → ℝ} {ν : Ω → ℝ} {f : X → Z} {enc : Ω → X → Z}

def observe (μ : X → ℝ) (f : X → Z) (z : Z) := bulk μ (fun x => f x = z)

omit [Fintype Ω] in
theorem observed (h : Distribution μ) (f : X → Z) :
    Distribution (observe μ f) := by
  refine ⟨fun _ => bulk_pos h.pos _,?_⟩
  simpa [observe,bulk,keep,h.total] using fibers μ (fun _ => True) f

theorem observed_bulk (μ : X → ℝ) (f : X → Z) (P : Z → Prop) :
    bulk (observe μ f) P = bulk μ (P ∘ f) := by
  rw [← fibers μ (P ∘ f) f]
  refine sum_congr rfl fun z _ => ?_
  unfold keep observe bulk
  rw [ite_sum_zero]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : f x = z <;> simp [h,keep]

omit [Fintype Z] in
theorem observed_support (h : Distribution μ) {z : Z} (hz : observe μ f z ≠ 0) :
    ∃ x, μ x ≠ 0 ∧ f x = z :=
  from_bulk (lt_of_le_of_ne (bulk_pos h.pos _) (Ne.symm hz))

def lottery (ν : Ω → ℝ) (μ : X → ℝ) (enc : Ω → X → Z) (z : Z) :=
  ∑ w, ν w * observe μ (enc w) z

theorem lottery_law (hv : Distribution ν) (hm : Distribution μ) (enc : Ω → X → Z) :
    Distribution (lottery ν μ enc) := by
  refine ⟨fun z => sum_nonneg fun w _ =>
    mul_nonneg (hv.pos w) ((observed hm (enc w)).pos z),?_⟩
  unfold lottery
  rw [sum_comm]
  refine Eq.trans (sum_congr rfl fun w _ => ?_) hv.total
  rw [← mul_sum,(observed hm _).total,mul_one]

omit [Fintype Z] in
theorem lottery_support (hm : Distribution μ) {z : Z} (hz : lottery ν μ enc z ≠ 0) :
    ∃ w x, μ x ≠ 0 ∧ enc w x = z := by
  obtain ⟨w,_,hw⟩ := exists_ne_zero_of_sum_ne_zero hz
  exact ⟨w,observed_support hm (right_ne_zero_of_mul hw)⟩

theorem lottery_bulk (ν : Ω → ℝ) (μ : X → ℝ) (enc : Ω → X → Z) (P : Z → Prop) :
    bulk (lottery ν μ enc) P = ∑ w, ν w * bulk μ (P ∘ enc w) := by
  have hh (w : Ω) : bulk μ (P ∘ enc w) = bulk (observe μ (enc w)) P :=
    (observed_bulk _ _ _).symm
  simp only [hh]
  simp only [bulk,mul_sum]
  rw [sum_comm (s := (univ : Finset Ω))]
  exact sum_congr rfl fun z _ => by by_cases h : P z <;> simp [lottery,h,keep]

end

end Mettapedia.Combinatorics.WitnessRigidity.AdviceChannel
