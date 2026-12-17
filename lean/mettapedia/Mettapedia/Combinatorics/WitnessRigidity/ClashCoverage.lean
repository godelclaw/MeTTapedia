import Mettapedia.Combinatorics.WitnessRigidity.ClashMiddle

/-!
# Equality forces exact coverage of the Cartesian product
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Clash

open Lift

variable {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y]
  {A B : X → Y} {U V : Z → Y}

structure Full (A B : X → Y) (U V : Z → Y) : Prop where
  cover : ∀ a b, ∃ t, A t = U a ∧ B t = V b
  unique : Function.Injective (fun p : Z × Z => U p.1 + V p.2)
  complete : Complete A B

theorem Split.full [Fintype X] [Fintype Z] (h : Split A B)
    (u : ∀ t, ∃ z, A t = U z) (v : ∀ t, ∃ z, B t = V z)
    (n : Fintype.card Z * Fintype.card Z ≤ Fintype.card X) : Full A B U V := by
  choose a i using u
  choose b j using v
  let pair (t : X) := (a t,b t)
  let mix (p : Z × Z) := U p.1 + V p.2
  have inj : Function.Injective (mix ∘ pair) := by
    intro x y g
    apply h.inj
    dsimp
    rw [i x,j x,i y,j y]
    exact g
  have d := Function.Injective.of_comp inj
  have eq := (Fintype.card_le_of_injective pair d).antisymm (by rwa [Fintype.card_prod])
  have s := ((Fintype.bijective_iff_injective_and_card pair).mpr ⟨d,eq⟩).surjective
  have r (c e) : ∃ t, A t = U c ∧ B t = V e := by
    obtain ⟨t,f⟩ := s (c,e)
    have k := Prod.mk.inj f
    exact ⟨t,by rw [i,k.1],by rw [j,k.2]⟩
  refine ⟨r,?_,fun y z => by rw [i y,j z]; exact r _ _⟩
  intro x y g
  obtain ⟨l,rfl⟩ := s x
  obtain ⟨m,rfl⟩ := s y
  exact congrArg pair (inj g)

end Clash
end Mettapedia.Combinatorics.WitnessRigidity
