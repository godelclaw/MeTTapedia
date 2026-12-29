import Mathlib.Combinatorics.SetFamily.LYM
import Mettapedia.Combinatorics.WitnessRigidity.FiniteCouplingCones

/-!
# Sharp price for each individual set-valued supply
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiniteCoupling
open Finset
open scoped Classical BigOperators

noncomputable section


universe u

variable {I : Type u}

theorem boolean_width (y : Finset I) (k : ℕ) :
    WidthBelow (fun _ => True) y k ↔ y.card.choose (y.card/2) ≤ k := by
  constructor
  · intro h
    let b := y.powersetCard (y.card/2)
    have he (a : Finset I) (ha : a ∈ b) := mem_powersetCard.mp ha
    rw [← card_powersetCard]
    apply h b (fun _ _ => trivial) (fun a ha => (he a ha).1)
    intro a ha c hc hne hle
    exact hne (eq_of_subset_of_card_le hle (by rw [(he c hc).2,(he a ha).2]))
  intro h b _ hy hb
  let f (a : Finset I) := a.subtype (· ∈ y)
  have he (a : Finset I) (ha : a ∈ b) : (f a).map (Function.Embedding.subtype _) = a :=
    subtype_map_of_mem (fun _ hi => hy a ha hi)
  have hi : Set.InjOn f b := by
    intro a ha c hc h
    rw [← he a ha,← he c hc,h]
  have ht : IsAntichain (· ⊆ ·) (↑(b.image f) : Set (Finset ↥y)) := by
    intro p hp q hq hne hle
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hq
    apply hb ha hc (fun e => hne (congrArg f e))
    rw [← he a ha,← he c hc]
    exact map_subset_map.mpr hle
  have hn := ht.sperner
  rw [card_image_of_injOn hi,Fintype.card_coe] at hn
  exact hn.trans h

theorem boolean_exact (c : Finset I → ℕ) :
    (∀ y, y.card.choose (y.card/2) ≤ c y) ↔
      ∀ (X : Type u) [Fintype X] (d s : X → Finset I),
        Thresholds d s → Routes d s (c ∘ s) := by
  simpa only [boolean_width,implies_true,true_implies] using
    (width_exact (Y := Finset I) (A := fun _ => True) trivial c)

end

end Mettapedia.Combinatorics.WitnessRigidity.FiniteCoupling
