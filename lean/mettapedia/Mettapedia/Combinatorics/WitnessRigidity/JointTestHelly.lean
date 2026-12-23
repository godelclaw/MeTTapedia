import Mettapedia.Combinatorics.WitnessRigidity.JointTestRegion
import Mettapedia.Combinatorics.WitnessRigidity.JointTestDuality

/-!
# Small certificates of joint infeasibility

The index set can be infinite. The size of an incompatible subfamily
is controlled by the number of free entries of a joint distribution.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.JointTest
open Finset

variable {X Y I : Type*} [Fintype X] [Fintype Y]
variable {p : X → ℝ} {q : Y → ℝ} {π : X × Y → ℝ}
variable {loss : I → X × Y → ℝ}

theorem Law.nonempty (hp : Law p) : Nonempty X := by
  obtain ⟨x,_⟩ := hp.exists_le 0 (by simp)
  exact ⟨x⟩

/-- Helly's theorem in the coordinates left after deleting a row and a column. -/
theorem joint_helly (hp : Law p) (hq : Law q)
    (h : ∀ s : Finset I, s.card ≤ (Fintype.card X - 1) * (Fintype.card Y - 1) + 1 →
      ∃ π, Joint p q π ∧ ∀ i ∈ s, mean π (loss i) ≤ 0) :
    ∃ π, Joint p q π ∧ ∀ i, mean π (loss i) ≤ 0 := by
  classical
  rcases isEmpty_or_nonempty I with hem | hne
  · exact ⟨_, independent hp hq, fun i => isEmptyElim i⟩
  obtain ⟨i₀⟩ := hne
  obtain ⟨x⟩ := hp.nonempty
  obtain ⟨y⟩ := hq.nonempty
  let F := fun i => (restrict x y) '' region p q (loss i)
  have he : (⋂ i, F i).Nonempty := by
    refine Convex.helly_theorem_compact' (𝕜 := ℝ)
      (fun i => (convex_region (loss i)).linear_image (restrict x y))
      (fun i => (compact_region (loss i)).image (restrict_continuous x y)) ?_
    intro s hs
    rw [interior_dim] at hs
    obtain ⟨π,hπ,hi⟩ := h s hs
    exact ⟨restrict x y π, Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr fun hmem =>
      ⟨π,⟨hπ,hi i hmem⟩,rfl⟩⟩
  obtain ⟨u,hu⟩ := he
  obtain ⟨π,⟨hπ,_⟩,h1⟩ := Set.mem_iInter.mp hu i₀
  refine ⟨π,hπ,?_⟩
  intro i
  obtain ⟨ρ,⟨hρ,hf⟩,h2⟩ := Set.mem_iInter.mp hu i
  rw [hπ.ext_restrict hρ x y (h1.trans h2.symm)]
  exact hf

/-- A checkable witness uses a bounded number of losses and two price lists. -/
theorem small_certificate (hp : Law p) (hq : Law q)
    (h : ¬ ∃ π, Joint p q π ∧ ∀ i, mean π (loss i) ≤ 0) :
    ∃ s : Finset I, s.card ≤ (Fintype.card X - 1) * (Fintype.card Y - 1) + 1 ∧
      ∃ g, Mix (fun i : s => loss i.val) g ∧
        ∃ a b, ∀ x y, a x + b y - (mean p a + mean q b) < g (x,y) := by
  by_contra! hno
  apply h
  apply joint_helly hp hq
  intro s hs
  have he : ∃ π, Joint p q π ∧ ∀ i : s, mean π (loss i.val) ≤ 0 := by
    by_contra hf
    obtain ⟨g,hg,a,b,hh⟩ := (certificate_iff (loss := fun i : s => loss i.val) hp).mp hf
    obtain ⟨x,y,hxy⟩ := hno s hs g hg a b
    exact (hh x y).not_ge hxy
  obtain ⟨π,hπ,hi⟩ := he
  exact ⟨π,hπ,fun i hmem => hi ⟨i,hmem⟩⟩

end Mettapedia.Combinatorics.WitnessRigidity.JointTest
