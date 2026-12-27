import MettapediaFourColor.StraightPoleFifths

/-!
# A positive rim must be a heptagon with two consecutive marks
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

theorem contributing {n : ℕ} (f : Index n → Prop) [DecidablePred f] (h : Spaced f)
    (large : 2 ≤ n) (positive : n + 5 < (Finset.univ.filter f).card + 6) :
    n = 2 ∧ ∃ i, f i ∧ f (i + 1) := by
  have count := fifths f h
  have eq : n = 2 ∨ n = 3 := by omega
  rcases eq with rfl|rfl
  · have near : ∀ i j : Index 2, i ≠ j → ¬Clash i j → i + 1 = j ∨ j + 1 = i := by
      unfold Clash
      decide +kernel
    obtain ⟨i,j,a,b,d⟩ := Finset.one_lt_card_iff.mp
      (show 1 < (Finset.univ.filter f).card by omega)
    have u := (Finset.mem_filter.mp a).2
    have v := (Finset.mem_filter.mp b).2
    exact ⟨rfl,(near i j d (no_clash h u v)).elim
      (fun r => ⟨i,u,r.symm ▸ v⟩) (fun r => ⟨j,v,r.symm ▸ u⟩)⟩
  have forced : ∀ i j k : Index 3, i ≠ j → i ≠ k → j ≠ k →
      Clash i j ∨ Clash i k ∨ Clash j k := by
    unfold Clash
    decide +kernel
  obtain ⟨i,j,k,a,b,c,d,e,g⟩ := Finset.two_lt_card_iff.mp
    (show 2 < (Finset.univ.filter f).card by omega)
  have u := (Finset.mem_filter.mp a).2
  have v := (Finset.mem_filter.mp b).2
  have w := (Finset.mem_filter.mp c).2
  exact ((no_clash h v w) (((forced i j k d e g).resolve_left (no_clash h u v)).resolve_left
    (no_clash h u w))).elim

end
end FourColor.Augment.Local.Straight.Surround
