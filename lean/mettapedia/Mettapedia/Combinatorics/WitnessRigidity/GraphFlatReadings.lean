import Mettapedia.Combinatorics.WitnessRigidity.GraphFlatRelation

/-!
# Bounding the number of ordered horizontal sign pairs
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.GraphFlat
open scoped Classical
open Finset Module Cross Cross.Ternary
variable {I J Y : Type*} [AddCommGroup Y] [Module F Y]

abbrev Cube (I : Type*) := I → Bool

def signsOf (s : Cube I) : Vec I := sign ∘ s

theorem signs_injective : Function.Injective (signsOf (I := I)) := by
  intro s t e
  exact funext fun i => (by decide : ∀ a b, sign a = sign b → a = b) _ _ (congrFun e i)

def both (p : Cube J × Cube J) : Pair J := (signsOf p.1,signsOf p.2)

theorem both_injective : Function.Injective (both (J := J)) :=
  fun _ _ e => Prod.ext (signs_injective (Prod.mk.inj e).1) (signs_injective (Prod.mk.inj e).2)

theorem readings [Fintype J] (S : Finset (Cube J × Cube J)) {a b : Pair J} (e : a ≠ b) :
    ∃ p : Pair J →ₗ[F] F, p a ≠ p b ∧ #((S.image both).image p) ≤ 2 := by
  have bound (p : Pair J →ₗ[F] F) (z : ∀ x, ∃ d, p (both x) = sign d) :
      #((S.image both).image p) ≤ 2 := by
    refine le_trans (b := #(univ.image sign)) (card_le_card ?_) ?_
    · intro u hu
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
      obtain ⟨x,_,rfl⟩ := mem_image.mp hv
      obtain ⟨d,r⟩ := z x
      exact mem_image.mpr ⟨d,mem_univ _,r.symm⟩
    exact card_image_le.trans_eq (by rw [card_univ,Fintype.card_bool])
  have t : a.1 ≠ b.1 ∨ a.2 ≠ b.2 := by
    by_contra! h
    exact e (Prod.ext h.1 h.2)
  rcases t with d|d
  · obtain ⟨i,z⟩ := Function.ne_iff.mp d
    exact ⟨(LinearMap.proj i).comp (LinearMap.fst F _ _),z,bound _ fun x => ⟨x.1 i,rfl⟩⟩
  obtain ⟨i,z⟩ := Function.ne_iff.mp d
  exact ⟨(LinearMap.proj i).comp (LinearMap.snd F _ _),z,bound _ fun x => ⟨x.2 i,rfl⟩⟩

variable [Fintype J] [DecidableEq J] {M : Family I J Y}

theorem pairs (P : Vec I → Y) (h : Midpoint M) (g : Kernel M) (s t v : Vec I)
    (S : Finset (Cube J × Cube J)) (r : ∀ x ∈ S, both x ∈ relation P M s t v) :
    #S ≤ 2 ^ Fintype.card J := by
  rw [← card_image_of_injective S both_injective]
  apply alphabet (by decide) _ (closed P M s t v) (relation_size P h g s t v)
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    exact r _ hx
  exact fun _ _ _ _ e => readings S e

end Mettapedia.Combinatorics.WitnessRigidity.GraphFlat
