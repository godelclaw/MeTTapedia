import Mettapedia.Combinatorics.WitnessRigidity.ThreePointAutomatic

/-!
# Exact observations and the full space of modular prices
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ThreePoint
open Finset JointTest LinearBudget
open scoped Classical

variable {X I : Type*} [Lattice X]
variable {f : X → ℝ} {x y z : X}

noncomputable section

variable [Fintype X] {p q : X → ℝ}
variable {A : I → X → ℝ}

theorem Exact.same (h : Exact A)
    (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a) (he : Recorded A p q) :
    Same p q := by
  have ht := h.mass hp hq he
  rcases le_or_gt (mean p 1) 0 with hz|hz
  · have hh := zero_law hp hz
    have hu := zero_law hq (ht.ge.trans hz)
    intro g _
    rw [hh,hu]
  obtain ⟨r,hr,hs,ho⟩ := exists_sort hq
  have h₀ : Recorded A p r := fun i => (he i).trans (hs _ (h.modular i)).symm
  have hw (g : X → ℝ) (hg : Modular g) (c d : ℝ)
      (hh : c * mean p g + d * mean p 1 ≤ 0) :
      c * mean q g + d * mean p 1 ≤ 0 := by
    have hu := (h _).mpr (hg.center c d).test hp hr ho h₀
      (by rw [mean_center]; exact hh)
    rwa [hs _ (hg.center c d),mean_center,← ht] at hu
  intro g hg
  have h₁ := hw g hg (mean p 1) (-mean p g) (by linarith)
  have h₂ := hw g hg (-mean p 1) (mean p g) (by linarith)
  exact mul_left_cancel₀ hz.ne' (show mean p 1 * mean q g = mean p 1 * mean p g by linarith)

/-- A family of observations gives the exact threshold
test precisely on distributive lattices and when its indistinguishability
relation coincides with that of all modular statistics. -/
theorem characterize :
    Exact A ↔ Distributes X ∧
      ∀ p q, (∀ a, 0 ≤ p a) → (∀ a, 0 ≤ q a) → (Recorded A p q ↔ Same p q) := by
  constructor
  · intro h
    exact ⟨(h.cancels).distributes,fun _ _ hp hq =>
      ⟨h.same hp hq,fun hh i => (hh _ (h.modular i)).symm⟩⟩
  rintro ⟨hd,hh⟩
  have hu : Determines A :=
    fun p q hp hq hs ht he => hd.distinguishes.unique hp hq hs ht ((hh _ _ hp hq).mp he)
  have hg (i) : Modular (A i) := by
    intro x y
    have he : Same (three x y x 0) (three (x ⊓ y) (x ⊔ y) x 0) := by
      intro g hm
      rw [mean_three,mean_three,hm x y]
    have hw := (hh _ _ (three_nn le_rfl _ _ _) (three_nn le_rfl _ _ _)).mpr he i
    simpa [mean_three] using hw
  exact fun _ => iff_test hg hu

theorem all_prices : Exact (fun g : {g : X → ℝ // Modular g} => g.val) ↔ Distributes X := by
  rw [characterize]
  exact ⟨And.left,fun hd => ⟨hd,fun _ _ _ _ =>
    ⟨fun h g hg => (h ⟨g,hg⟩).symm,fun h i => (h _ i.property).symm⟩⟩⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ThreePoint
