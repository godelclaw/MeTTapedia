import Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchorRoute

/-!
# Combining local observations with shared coordinates
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchor
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade ArrayBand

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

variable {P : Finset (Finset J)} {τ : J → Fin r} {G : Finset I}
variable {F : Finset J → Mask r l → Fin t → Finset I}
variable {Z : I → Finset J} {X Y : Finset J}


structure Compatible (P : Finset (Finset J)) (τ : J → Fin r)
    (V : Finset (Finset I)) (G : Finset I) (Z : I → Finset J)
    (F : Finset J → Mask r l → Fin t → Finset I) : Prop where
  present : ∀ i ∈ G, Z i ∈ P
  injective : ∀ X ∈ P, Set.InjOn τ X
  inside : ∀ X ∈ P, ∀ x c i, i ∈ F X x c → Z i = X
  hit : ∀ i ∈ G, ∀ j, Deficit V i j → ∃ x c, i ∈ F (Z i) x c ∧ j ∉ F (Z i) x c
  apart : ∀ X ∈ P, ∀ Y ∈ P, X ≠ Y → ∀ x y c d i j,
    i ∈ F X x c → j ∈ F Y y d → Deficit V i j →
    ∃ a ∈ X ∩ Y, x (τ a) ≠ y (τ a)

variable [NeZero l]

def merged (P : Finset (Finset J)) (τ : J → Fin r)
    (F : Finset J → Mask r l → Fin t → Finset I)
    (σ : J → Mask r l) (π : Mask r l → Finset J → Equiv.Perm (Fin t))
    (p : Mask r l × Fin t) :=
  P.biUnion fun X => F X (p.1+route τ X σ) (π p.1 X p.2)

theorem Compatible.merge (h : Compatible P τ V G Z F)
    (σ : J → Mask r l) (π : Mask r l → Finset J → Equiv.Perm (Fin t))
    (hi : i ∈ G) (hd : Deficit V i j) :
    ∃ p, i ∈ merged P τ F σ π p ∧ j ∉ merged P τ F σ π p := by
  obtain ⟨x,c,hx,hj⟩ := h.hit i hi j hd
  obtain ⟨y,rfl⟩ := (Equiv.addRight (route τ (Z i) σ)).surjective x
  obtain ⟨d,rfl⟩ := (π y (Z i)).surjective c
  have hh := h.present i hi
  refine ⟨(y,d),mem_biUnion.mpr ⟨_,hh,hx⟩,?_⟩
  intro hm
  obtain ⟨Y,hy,hY⟩ := mem_biUnion.mp hm
  by_cases he : Z i = Y
  · subst Y
    exact hj hY
  obtain ⟨a,ha,hn⟩ := h.apart _ hh _ hy he _ _ _ _ _ _ hx hY hd
  obtain ⟨h₁,h₂⟩ := mem_inter.mp ha
  change (y+route τ (Z i) σ) (τ a) ≠ (y+route τ Y σ) (τ a) at hn
  exact hn (by rw [Pi.add_apply,Pi.add_apply,route_at (h.injective _ hh) h₁,
    route_at (h.injective _ hy) h₂])

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchor
