import MettapediaFourColor.LocalPortOddRimSync

/-!
# One bit of scheduling choice replaces the third round
-/
namespace FourColor.Augment.Local.Port.Dual.OddRim
open SimpleGraph Mettapedia.GraphTheory.FourColor
open Moment.Chamber Moment.Chamber.Layer Moment.Chamber.Layer.Batch
open FiniteBipyramid
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {k : ℕ}

open Crown (ink)

variable {p q : Site k → Ink}

/-- A single test of the two ends of the specified seam decides
which of two first directions reaches the common target. -/
theorem adaptive (hp : Vertex.Proper (polesOff k) p) (j : Index k) :
    ToTarget (polesOff k) p (finish j) (ink 2) (ink 1) ∨
    ToTarget (polesOff k) p (finish j) (ink 3) (ink 1) := by
  by_cases b : (p (rim j)).2 = (p (rim (j+1))).2
  · have c : Batch.cut (ink 3) p (rim j) ≠ Batch.cut (ink 3) p (rim (j+1)) :=
      (show ∀ x y : Ink, x ≠ y → x.2 = y.2 → bit (ink 3) x ≠ bit (ink 3) y
        by decide +kernel) _ _ (hp (next j)) b
    right
    apply (target_iff hp (restrict (final_full j)) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).mpr
    have r (x : Index k) : Batch.cut (ink 1) (finish j) (rim x) = seam j x := by
      have eq : ∀ a : Ink, bit (ink 1) a = a.1 := by decide +kernel
      rw [Batch.cut,eq]; rfl
    rintro _ _ ⟨adj,⟨x,rfl⟩,⟨y,rfl⟩⟩ s t
    rw [r,r] at t
    rcases consecutive adj with rfl|rfl
    · obtain rfl := (one_seam j x).mp t
      exact c s
    obtain rfl := (one_seam j y).mp t.symm
    exact c s.symm
  exact Or.inl ((join_at hp j).mpr b)

theorem repair (hp : Vertex.Proper (polesOff k) p) (j : Index k) :
    Vertex.Route (polesOff k) p (finish j) ∧
      Vertex.Proper (FiniteBipyramid.graph (2 * k)) (finish j) := by
  refine ⟨?_,final_full j⟩
  rcases adaptive hp j with ⟨_,u,v⟩ | ⟨_,u,v⟩ <;> exact u.route.trans v.route

/-- On each actual spherical bipyramid every proper subfamily
synchronizes in the fixed two rounds. A third round synchronizes
even the entire set of legal starts, with no bound on the rim size. -/
theorem sharp (k : ℕ) (pos : 0 < k) :
    SphericalSixStarSupply.Sphere (FiniteBipyramid.graph (2 * k)) (rotation (2 * k)) ∧
    Function.Injective (blocked (k := k)) ∧
    (∀ i : Index k, Vertex.Proper (polesOff k) (blocked i) ∧
      ¬∃ q, Vertex.Proper (FiniteBipyramid.graph (2 * k)) q ∧ ∀ x, q (rim x) = blocked i (rim x)) ∧
    (∀ S : Set (Index k), Unite S ↔ S ≠ Set.univ) ∧
    (∃ q, Vertex.Proper (FiniteBipyramid.graph (2 * k)) q ∧
      ∀ p, Vertex.Proper (polesOff k) p → Three p q) :=
  ⟨FiniteBipyramid.sphere _,fun _ _ h => distinct h,fun i =>
    ⟨proper i,fun ⟨_,h,t⟩ => no_extension pos i h t⟩,proper_subset,
    initial 0,initial_full _,fun _ h => synchronize h 0⟩

end
end FourColor.Augment.Local.Port.Dual.OddRim
