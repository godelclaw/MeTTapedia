import Mettapedia.Combinatorics.WitnessRigidity.ClashCoverage

/-!
# Counting the necessary values on the middle slice
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Clash

open Lift

variable {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y]
  {A B : X → Y} {U V : Z → Y}

omit [AddCommGroup X] in
theorem Full.diagonal (r : Full A B U V) :
    Function.Injective (fun z => U z - V z) := by
  intro a b e
  have g : (a,b) = (b,a) := r.unique (show U a + V b = U b + V a from
    sub_eq_sub_iff_add_eq_add.mp e)
  exact (Prod.mk.inj g).1

theorem Split.reach [Finite X] (h : Split A B)
    (r : Full A B U V) (z z₀ : Z) (t₀ : X) :
    ∃ t, A t - B (-t) - (A t₀ - B (-t₀)) = U z - V z - (U z₀ - V z₀) := by
  obtain ⟨y,a,b⟩ := r.cover z z
  obtain ⟨x,g,k⟩ := r.cover z₀ z₀
  obtain ⟨i,v⟩ := h.change r.complete y y
  obtain ⟨j,w⟩ := h.change r.complete x x
  obtain ⟨d,l⟩ := h.change r.complete t₀ (-t₀)
  obtain ⟨t,e⟩ := h.middle r.complete (i+ -j+d)
  exact ⟨t,by rw [e,h.add,h.add,h.neg,v,w,l,a,b,g,k]; abel⟩

theorem Split.bound [Fintype X] [Fintype Z] (h : Split A B)
    (u : ∀ t, ∃ z, A t = U z) (v : ∀ t, ∃ z, B t = V z)
    (n : Fintype.card Z * Fintype.card Z ≤ Fintype.card X)
    (z₀ : Z) (t₀ : X) {M : Type*} [Fintype M] (out : M → Y)
    (sound : ∀ z t, A t - B (-t) - (A t₀ - B (-t₀)) = U z - V z - (U z₀ - V z₀) →
       ∃ j, out j = U z - V z) :
    Fintype.card Z ≤ Fintype.card M := by
  have r := h.full u v n
  have f (z : Z) : ∃ j, out j = U z - V z := by
    obtain ⟨t,e⟩ := h.reach r z z₀ t₀
    exact sound z t e
  choose j e using f
  exact Fintype.card_le_of_injective j (fun a b g => r.diagonal
    (by dsimp; rw [← e a,← e b,g]))

end Clash
end Mettapedia.Combinatorics.WitnessRigidity
