import Mettapedia.Combinatorics.WitnessRigidity.SpliceBounds

/-!
# Preserving either direction of majorization characterizes separated masks
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SpliceMasks
open Finset
open scoped Classical BigOperators

noncomputable section


variable {I C : Type*} {X : I → Type*} {M : (∀ i, X i) → I → C}
variable {x y : ∀ i, X i} {p q : ∀ i, C → X i}

variable [Fintype I] [Fintype C] [∀ i, Fintype (X i)]

variable [Nonempty C]

def point {T : Type*} (x y : T) : ℚ := if y = x then 1 else 0

theorem point_majorizes {T : Type*} [Fintype T] (x y : T) :
    Majorizes (point x) (point y) := by
  have he : point y = point x ∘ Equiv.swap x y := by
    funext a
    have hh : Equiv.swap x y a = x ↔ a = y := by
      exact ⟨fun h => (Equiv.swap x y).injective (by simpa using h),fun h => by simp [h]⟩
    simp [point,hh]
  rw [he]
  exact Majorizes.relabel _ _

omit [Fintype C] [Nonempty C] in
theorem Covers.of_total (h : ∀ p : ∀ i, C → X i,
    (∑ x, picked M (fun i c => point (p i c)) x) = 1) : Covers M := by
  intro p
  by_contra! hn
  have hh : ∑ x, picked M (fun i c => point (p i c)) x = 0 := by
    apply sum_eq_zero
    intro x _
    have ht := hn x
    unfold FitsMask at ht
    push Not at ht
    obtain ⟨i,hi⟩ := ht
    exact prod_eq_zero (mem_univ i) (by simp [point,hi.symm])
  exact zero_ne_one (hh.symm.trans (h p))

theorem separated_iff_upper : Separated M ↔
    ∀ (v : ∀ i, X i → ℚ) (w : ∀ i, C → X i → ℚ),
      (∀ i c, Majorizes (v i) (w i c)) →
        Majorizes (fun x : ∀ i, X i => ∏ i, v i (x i)) (picked M w) := by
  refine ⟨fun h _ _ => h.resolves.upper,fun h => covers_iff.mp (Covers.of_total ?_)⟩
  intro p
  obtain ⟨c⟩ := ‹Nonempty C›
  rw [← (h (fun i => point (p i c)) (fun i j => point (p i j))
    (fun _ _ => point_majorizes _ _)).total,← Fintype.prod_sum (fun i => point (p i c))]
  simp [point]

theorem separated_iff_lower : Separated M ↔
    ∀ (v : ∀ i, X i → ℚ) (w : ∀ i, C → X i → ℚ),
      (∀ i c, Majorizes (w i c) (v i)) →
        Majorizes (picked M w) (fun x : ∀ i, X i => ∏ i, v i (x i)) := by
  refine ⟨fun h _ _ => h.resolves.lower,fun h => covers_iff.mp (Covers.of_total ?_)⟩
  intro p
  obtain ⟨c⟩ := ‹Nonempty C›
  rw [(h (fun i => point (p i c)) (fun i j => point (p i j))
    (fun _ _ => point_majorizes _ _)).total,← Fintype.prod_sum (fun i => point (p i c))]
  simp [point]

end

end Mettapedia.Combinatorics.WitnessRigidity.SpliceMasks
