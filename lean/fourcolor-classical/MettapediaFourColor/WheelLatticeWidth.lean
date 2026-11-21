import MettapediaFourColor.LatticeBoundarySupply

/-!
# A six-wheel and its six hats occupy five lines in every direction

This is a fixed geometric identity on unit lattice steps. Translation
preserves line counts, and enlargement of the support preserves the bound.
-/
namespace FourColor.WheelLatticeWidth

open TriangularDirections TriangularLatticeLines

def wheel : Finset (ℤ × ℤ) :=
  {0} ∪ Finset.univ.image vector ∪
    Finset.univ.image (fun i : ZMod 6 => vector i + vector (i+1))

theorem lines (i : ZMod 6) : (wheel.image (line i)).card = 5 := by
  revert i
  decide

theorem translated_lines (center : ℤ × ℤ) (i : ZMod 6) :
    ((wheel.image (fun p => center+p)).image (line i)).card = 5 := by
  have images : (wheel.image (fun p => center+p)).image (line i) =
      (wheel.image (line i)).image (fun r => line i center+r) := by
    simp only [Finset.image_image]
    congr 1
    funext p
    exact line_add i center p
  rw [images,Finset.card_image_of_injective _ (fun _ _ same => add_left_cancel same),lines]

theorem wide (S : Finset (ℤ × ℤ)) (center : ℤ × ℤ)
    (hub : center ∈ S)
    (petals : ∀ i : ZMod 6, center + vector i ∈ S)
    (hats : ∀ i : ZMod 6, center + (vector i + vector (i+1)) ∈ S) :
    ∀ i : ZMod 6, 5 ≤ (S.image (line i)).card := by
  have subset : wheel.image (fun p => center+p) ⊆ S := by
    intro q member
    obtain ⟨p,in_wheel,rfl⟩ := Finset.mem_image.mp member
    simp only [wheel,Finset.mem_union,Finset.mem_singleton] at in_wheel
    rcases in_wheel with (at_hub | in_petals) | in_hats
    · simpa only [at_hub,add_zero] using hub
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp in_petals
      exact petals i
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp in_hats
      exact hats i
  intro i
  have count := Finset.card_le_card (Finset.image_subset_image (f := line i) subset)
  rw [translated_lines] at count
  exact count

end FourColor.WheelLatticeWidth
