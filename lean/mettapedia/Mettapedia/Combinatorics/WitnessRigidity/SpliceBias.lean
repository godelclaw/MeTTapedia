import Mettapedia.Combinatorics.WitnessRigidity.SpliceDeviation

/-!
# Two terms suffice for exclusive overlap with a stable reader
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SpliceMasks
open Finset CrossRead SkipLaw
open scoped Classical

noncomputable section

open PercentRead CrossMass

variable {I : Type*} [Fintype I] {m : Bits I → ℝ} {i j : I} {x y : Bits I}
variable {U V : Bits I → Finset I} {T : I → Bits I → ℝ}

variable {P : Bits I → Prop} {θ b : ℝ} {a : I → Bits I → ℝ}

variable {O : Bits I → Finset I}

def overlap (U V O : Bits I → Finset I) (x : Bits I) := (U x ∩ V x) \ O x

theorem difference (m : Bits I → ℝ) (P : Bits I → Prop) (a : I → Bits I → ℝ)
    (U V O : Bits I → Finset I) :
    reading m P a (overlap U V O) =
      reading m P a (minus U O) - reading m P a (minus U (fun x => V x ∪ O x)) := by
  rw [reading,reading,reading,← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  rw [← mul_sub]
  have hs : U x \ (V x ∪ O x) ⊆ U x \ O x :=
    fun i hi => mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1,
      fun ho => (mem_sdiff.mp hi).2 (mem_union_right _ ho)⟩
  have he : (U x \ O x) \ (U x \ (V x ∪ O x)) = overlap U V O x := by
    ext i
    simp [overlap]
    tauto
  have hh := sum_sdiff (f := fun i => a i x) hs
  rw [he] at hh
  exact congrArg (keep m P x * ·) (eq_sub_of_add_eq hh)

/-- Only the second reader and the exclusion have to be stable.
The first reader can be any universally normalizing mask. -/
theorem two_terms (hm : Distribution m) (hu : Preserves U) (hv : Stable V) (ho : Stable O)
    (hp : 0 < bulk m P) (hb : ∀ i x, |a i x| ≤ b) (ht : |θ| * b ≤ 1/2)
    (hr : ∀ s, Row m (fun i x => 1 + s * a i x)) :
    θ * reading m P a (overlap U V O) ≤
      4 * θ^2 * reading m P (squares a) (minus U O) - 2 * bulk m P * Real.log (bulk m P) := by
  have hn : |(-θ)| * b ≤ 1/2 := by rwa [abs_neg]
  have h₁ := quadratic hm (stable_iff_preserving.mp ho U hu) hp hb ht (hr θ)
  have h₂ := quadratic hm (stable_iff_preserving.mp (stable_union hv ho) U hu) hp hb hn (hr (-θ))
  have hs (x) : minus U (fun x => V x ∪ O x) x ⊆ minus U O x :=
    fun i hi => mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1,
      fun hh => (mem_sdiff.mp hi).2 (mem_union_right _ hh)⟩
  rw [neg_sq] at h₂
  rw [difference]
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left (square_mono (a := a) (P := P) hm hs)
    (sq_nonneg θ)]

theorem pair_deviation (hm : Distribution m) (hu : Stable U) (hv : Stable V) (ho : Stable O)
    (hp : 0 < bulk m P) (hb : ∀ i x, |a i x| ≤ b) (ht : |θ| * b ≤ 1/2)
    (hr : ∀ s, Row m (fun i x => 1 + s * a i x)) :
    θ * reading m P a (overlap U V O) ≤
      2 * bulk m P * (2 * b^2 * θ^2 * Fintype.card I - Real.log (bulk m P)) := by
  have hh := two_terms hm (universal_iff.mpr (separated_of_stable hu)) hv ho hp hb ht hr
  have hs := square_max (U := minus U O) (P := P) hm hb
  linarith only [hh,mul_le_mul_of_nonneg_left hs (sq_nonneg θ)]

end

end Mettapedia.Combinatorics.WitnessRigidity.SpliceMasks
