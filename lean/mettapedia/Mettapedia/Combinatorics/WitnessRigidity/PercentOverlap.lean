import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mettapedia.Combinatorics.WitnessRigidity.PercentDeviation

/-!
# How much selection bias can a shared address introduce?
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PercentRead
open Finset CrossRead CrossMass SkipLaw
open scoped Classical

noncomputable section

variable {I : Type*} [Fintype I] {m : Bits I → ℝ} {i j : I} {x y : Bits I}
variable {U V : Bits I → Finset I} {T : I → Bits I → ℝ}

variable {P : Bits I → Prop} {θ b : ℝ} {a : I → Bits I → ℝ}

variable {O : Bits I → Finset I}

omit [Fintype I] in
theorem stable_union (hu : Stable U) (hv : Stable V) :
    Stable (fun x => U x ∪ V x) := by
  intro x y he
  change U y ∪ V y = U x ∪ V x
  rw [hu x y (fun i hi => he _ (mem_union_left _ hi)),
    hv x y (fun i hi => he _ (mem_union_right _ hi))]

omit [Fintype I] in
theorem inclusion (A B W : Finset I) (g : I → ℝ) :
    ∑ i ∈ (A ∩ B) \ W, g i = (∑ i ∈ A ∪ W, g i) + (∑ i ∈ B ∪ W, g i) -
      (∑ i ∈ (A ∪ W) ∪ (B ∪ W), g i) - ∑ i ∈ W, g i := by
  have hh : W ⊆ (A ∪ W) ∩ (B ∪ W) :=
    fun i hi => mem_inter.mpr ⟨mem_union_right _ hi,mem_union_right _ hi⟩
  have he : ((A ∪ W) ∩ (B ∪ W)) \ W = (A ∩ B) \ W := by
    ext i
    simp
    tauto
  have ht := sum_sdiff (f := g) hh
  rw [he] at ht
  rw [← sum_union_inter]
  linarith only [ht]

/-- The selected overlap may fail stability even if each observation is
stable. Four stable observations suffice to estimate it. -/
theorem overlap_deviation (hm : Distribution m) (hu : Stable U) (hv : Stable V)
    (ho : Stable O) (hp : 0 < bulk m P)
    (hb : ∀ i x, |a i x| ≤ b) (ht : |θ| * b ≤ 1/2)
    (hr : ∀ s, Row m (fun i x => 1 + s * a i x)) :
    θ * reading m P a (fun x => (U x ∩ V x) \ O x) ≤
      4 * bulk m P * (2 * b^2 * θ^2 * Fintype.card I - Real.log (bulk m P)) := by
  have hn : |(-θ)| * b ≤ 1/2 := by rwa [abs_neg]
  have h₁ := deviation hm (stable_union hu ho) hp hb ht (hr θ)
  have h₂ := deviation hm (stable_union hv ho) hp hb ht (hr θ)
  have h₃ := deviation hm (stable_union (stable_union hu ho) (stable_union hv ho))
    hp hb hn (hr (-θ))
  have h₄ := deviation hm ho hp hb hn (hr (-θ))
  rw [neg_sq] at h₃ h₄
  have hh : reading m P a (fun x => (U x ∩ V x) \ O x) =
      reading m P a (fun x => U x ∪ O x) + reading m P a (fun x => V x ∪ O x) -
      reading m P a (fun x => (U x ∪ O x) ∪ (V x ∪ O x)) - reading m P a O := by
    simp only [reading,inclusion,mul_sub,mul_add,sum_add_distrib,sum_sub_distrib]
  rw [hh]
  linarith only [h₁,h₂,h₃,h₄]

end

end Mettapedia.Combinatorics.WitnessRigidity.PercentRead
