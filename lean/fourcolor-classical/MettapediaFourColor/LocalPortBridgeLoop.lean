import MettapediaFourColor.LocalPortChallenge

/-!
# An eight-step loop for two adjacent sixes flanked by fives

Label the rim 0 through 7 in order. The hexagonal centres h,j
see 012,456 respectively. The pentagonal centres x,y see 234,670.
Both are adjacent to h and j, which are themselves adjacent.
-/
namespace FourColor.Augment.Local.Port.Dual.PlanarCuts
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Bridge
open Measure
abbrev A : Ink := (0,1)
abbrev B : Ink := (1,0)
abbrev C : Ink := (1,1)
abbrev W := Word 8
abbrev Mask := Fin 8 → F2

abbrev fits (u v r s t : Ink) := ∃ x : Ink, x ≠ u ∧ x ≠ v ∧ x ≠ r ∧ x ≠ s ∧ x ≠ t

abbrev fill (w : W) :=
  ∃ h : Ink, h ≠ w 0 ∧ h ≠ w 1 ∧ h ≠ w 2 ∧
  ∃ j : Ink, j ≠ h ∧ j ≠ w 4 ∧ j ≠ w 5 ∧ j ≠ w 6 ∧
    fits h j (w 2) (w 3) (w 4) ∧ fits h j (w 6) (w 7) (w 0)

abbrev w₀ : W := ![0,A,B,0,C,A,B,A]
abbrev m₀ : Mask := ![0,0,0,1,0,1,0,0]
abbrev w₁ : W := ![0,A,B,A,C,0,B,A]
abbrev m₁ : Mask := ![0,0,0,0,0,0,0,1]
abbrev w₂ : W := ![0,A,B,A,C,0,B,C]
abbrev m₂ : Mask := ![0,0,0,0,1,1,1,1]
abbrev w₃ : W := ![0,A,B,A,B,A,C,B]
abbrev m₃ : Mask := ![0,0,0,0,1,0,0,0]
abbrev w₄ : W := ![0,A,B,A,0,A,C,B]
abbrev m₄ : Mask := ![0,0,0,0,0,1,0,1]
abbrev w₅ : W := ![0,A,B,A,0,B,C,A]
abbrev m₅ : Mask := ![0,0,0,1,0,0,0,0]
abbrev w₆ : W := ![0,A,B,C,0,B,C,A]
abbrev m₆ : Mask := ![0,0,0,1,1,1,1,0]
abbrev w₇ : W := ![0,A,B,0,C,A,0,A]
abbrev m₇ : Mask := ![0,0,0,0,0,0,1,0]
abbrev entry : W := ![0,A,0,B,C,A,0,A]
abbrev entryMask : Mask := ![0,0,1,1,0,0,1,0]

private theorem step₀ : directs fill w₀ A m₀ := by
  unfold directs changes
  decide +kernel

private theorem step₁ : directs fill w₁ B m₁ := by
  unfold directs changes
  decide +kernel

private theorem step₂ : directs fill w₂ A m₂ := by
  unfold directs changes
  decide +kernel

private theorem step₃ : directs fill w₃ B m₃ := by
  unfold directs changes
  decide +kernel

private theorem step₄ : directs fill w₄ C m₄ := by
  unfold directs changes
  decide +kernel

private theorem step₅ : directs fill w₅ B m₅ := by
  unfold directs changes
  decide +kernel

private theorem step₆ : directs fill w₆ C m₆ := by
  unfold directs changes
  decide +kernel

private theorem step₇ : directs fill w₇ B m₇ := by
  unfold directs changes
  decide +kernel

private theorem stepIn : directs fill entry B entryMask := by
  unfold directs changes
  decide +kernel

variable {b : Measure 8}

private theorem advance {w v : W} {a : Ink} {t : Mask}
    (fail : ∀ q, 0 < b.mass q → ¬fill q) (nz : a ≠ 0) (go : directs fill w a t)
    (toWord : ∀ i, paint w a t i = v i) : b.mass w ≤ b.mass v := by
  rw [← funext toWord]
  exact (push fail nz go).mass_le nz

/-- All eight phase counts are equal by the loop. The other entrance
would force a direct filling, so it has no witnesses. -/
theorem one_way (fail : ∀ q, 0 < b.mass q → ¬fill q) : ¬0 < b.mass entry := by
  have back : b.mass w₀ ≤ b.mass w₇ := by
    calc
      b.mass w₀ ≤ b.mass w₁ := advance fail (by decide) step₀ (by decide +kernel)
      _ ≤ b.mass w₂ := advance fail (by decide) step₁ (by decide +kernel)
      _ ≤ b.mass w₃ := advance fail (by decide) step₂ (by decide +kernel)
      _ ≤ b.mass w₄ := advance fail (by decide) step₃ (by decide +kernel)
      _ ≤ b.mass w₅ := advance fail (by decide) step₄ (by decide +kernel)
      _ ≤ b.mass w₆ := advance fail (by decide) step₅ (by decide +kernel)
      _ ≤ b.mass w₇ := advance fail (by decide) step₆ (by decide +kernel)
  have last : paint w₇ B m₇ = w₀ := funext (by decide +kernel)
  have incoming : paint entry B entryMask = w₀ := funext (by decide +kernel)
  intro pos
  rw [← last] at back incoming
  exact fail _ (Measure.enter (by decide) (push fail (by decide) step₇) back
    (push fail (by decide) stepIn) incoming pos) (by decide +kernel)

end Bridge
end
end FourColor.Augment.Local.Port.Dual.PlanarCuts
