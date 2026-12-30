import Mettapedia.Combinatorics.WitnessRigidity.PairGroundEquality

/-!
# A common core with equally large disjoint private blocks
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PairGround
open Finset PersistentProbe
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}
variable {F : Finset I → Finset I}

structure Blocks (U : Finset I) (F : Finset I → Finset I) (m n : ℕ) : Prop where
  size : U.card = m
  separate : ∀ A ⊆ U, Disjoint U (F A)
  card : ∀ A ⊆ U, (F A).card = n
  apart : ∀ ⦃A B⦄, A ⊆ U → B ⊆ U → A ≠ B → Disjoint (F A) (F B)

theorem blocks (m n : ℕ) :
    ∃ (I : Type) (U : Finset I) (F : Finset I → Finset I), Blocks U F m n := by
  let I := Fin m ⊕ (Finset (Fin m) × Fin n)
  let f : Fin m → I := Sum.inl
  let U := univ.image f
  let code := fun A : Finset I => univ.filter (fun i : Fin m => f i ∈ A)
  let g : Finset I → Fin n → I := fun A j => Sum.inr (code A,j)
  let F := fun A => univ.image (g A)
  have he (A) (ha : A ⊆ U) : (code A).image f = A := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hi).2
    intro hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp (ha hx)
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩
  refine ⟨I,U,F,?_,?_,?_,?_⟩
  · rw [show U = univ.image f from rfl,card_image_of_injective _ (show Function.Injective f
      from Sum.inl_injective),card_univ,Fintype.card_fin]
  · intro A _
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨_,_,rfl⟩ := mem_image.mp hx
    obtain ⟨_,_,hh⟩ := mem_image.mp hy
    contradiction
  · intro A _
    have hi : Function.Injective (g A) := fun _ _ h =>
      congrArg Prod.snd (Sum.inr.inj h)
    exact (card_image_of_injective _ hi).trans (card_univ.trans (Fintype.card_fin n))
  intro A B ha hb hn
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,_,hh⟩ := mem_image.mp hy
  have hc : code B = code A := congrArg Prod.fst (Sum.inr.inj hh)
  exact hn ((he A ha).symm.trans ((congrArg (image f) hc.symm).trans (he B hb)))

theorem all_sites (ht : 0 < t) (hm : t ≤ U.card) :
    core (U.powersetCard t) = U := by
  apply Subset.antisymm
  · intro i hi
    obtain ⟨A,ha,hx⟩ := mem_core.mp hi
    exact (mem_powersetCard.mp ha).1 hx
  intro i hi
  obtain ⟨A,ha,hs,hc⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr hi)
    ((card_singleton i).le.trans ht) hm
  exact mem_core.mpr ⟨A,mem_powersetCard.mpr ⟨hs,hc⟩,ha (mem_singleton_self _)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.PairGround
