import MettapediaFourColor.HexTurnMarkCount

/-!
# Euler supplies the number of independent comparisons
-/
namespace FourColor.HexTurn.Net
open SimpleGraph Finset Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

variable {V : Type} {G : SimpleGraph V} {D : V → Prop} {l : V → F2}

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

omit [DecidableEq V] in
theorem palette_count (D : V → Prop) (l : V → F2) :
    Fintype.card V ≤ Fintype.card (Site D) + Fintype.card (Colour D l 0) +
      Fintype.card (Colour D l 1) := by
  let f : (Site D ⊕ Colour D l 0 ⊕ Colour D l 1) → V :=
    Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val)
  have sur : Function.Surjective f := by
    intro x
    by_cases h : D x
    · exact ⟨.inl ⟨x,h⟩,rfl⟩
    rcases (by decide : ∀ a : F2, a = 0 ∨ a = 1) (l x) with t|t
    · exact ⟨.inr (.inl ⟨x,h,t⟩),rfl⟩
    exact ⟨.inr (.inr ⟨x,h,t⟩),rfl⟩
  simpa only [Fintype.card_sum,add_assoc] using Fintype.card_le_of_surjective f sur

variable (p : Panels G D) (s : Level G D l)
  (rot : SimpleGraphDartRotation.Data G) (sph : SphericalSixStarSupply.Sphere G rot)

include p s in
omit [DecidableEq V] in
theorem Panels.darts (deg : ∀ x, D x → G.degree x = 5)
    (link : ∀ x, Link G x) :
    30 * Fintype.card (Face G D) ≤ Fintype.card G.Dart := by
  let _ := Fintype.ofFinite (Leaving G D)
  let _ := Fintype.ofFinite (Arriving G D)
  let _ := Fintype.ofFinite (U G D)
  have x : Fintype.card (Marks (Face G D)) = Fintype.card (Site D) :=
    Fintype.card_congr p.equiv
  have y := Fintype.card_le_of_embedding (leaving deg).some
  have z := Fintype.card_le_of_embedding (p.arriving link).some
  have a := Fintype.card_le_of_embedding (p.outside s link).some
  have b := Fintype.card_le_of_embedding (collect G D)
  simp only [Marks,Sides,Side,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,
    Fintype.card_bool] at x y z a b
  omega

include sph in
theorem dart_count : Fintype.card G.Dart + 12 = 6 * Fintype.card V := by
  have h := SphericalSixStarSupply.curvature G rot sph
  rw [sum_sub_distrib,Finset.sum_const,card_univ,nsmul_eq_mul,← Nat.cast_sum] at h
  have t : (∑ v, G.degree v) = Fintype.card G.Dart := by
    convert G.dart_card_eq_sum_degrees.symm using 1
    exact Finset.sum_congr rfl fun v _ => G.degree_instance_independent v _ _
  rw [t] at h
  omega

include p s sph in
theorem Panels.count (deg : ∀ x, D x → G.degree x = 5) (link : ∀ x, Link G x) :
    2 * Fintype.card (Face G D) + 2 ≤
      Fintype.card (Colour D l 0) + Fintype.card (Colour D l 1) := by
  have z := p.darts s deg link
  have h := dart_count rot sph
  have f := palette_count D l
  have x : Fintype.card (Marks (Face G D)) = Fintype.card (Site D) :=
    Fintype.card_congr p.equiv
  simp only [Marks,Fintype.card_prod,Fintype.card_fin] at x
  omega

end
end FourColor.HexTurn.Net
