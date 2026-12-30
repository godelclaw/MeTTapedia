import Mettapedia.Combinatorics.WitnessRigidity.AddressMixSplice

/-!
# How many addresses remain possible for an incomplete first word?
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AddressMix
open Finset CrossRead
open scoped Classical

noncomputable section

variable {I X : Type} [AddCommGroup X] {P : Finset I} {x y : Bits I}

structure Code (I X : Type) [AddCommGroup X] [Fintype I] where
  data : Bits I → Bits X
  weight : I → X
  tag : I → Bool
  recover : ∀ x y, data x = data y → sumBits weight univ x = sumBits weight univ y → x = y
  distinct : Function.Injective (fun i => (tag i, weight i))

variable [Fintype I] {C : Code I X}

def Code.key (C : Code I X) (x : Bits I) := sumBits C.weight univ x

def Code.reach (C : Code I X) (P : Finset I) (x : Bits I) :=
  univ.image fun z => C.key (splice P x z)

theorem Code.mem (C : Code I X) (P : Finset I) (x z : Bits I) :
    C.key (splice P x z) ∈ C.reach P x := mem_image_of_mem _ (mem_univ z)

theorem Code.some (C : Code I X) (P : Finset I) (x : Bits I) : (C.reach P x).Nonempty :=
  ⟨_,C.mem P x x⟩

theorem Code.capacity (C : Code I X) (P : Finset I) (x : Bits I) :
    Pᶜ.card ≤ 2 * (C.reach P x).card := by
  let f (i : I) := (C.tag i,sumBits C.weight P x + C.weight i)
  have hi : Function.Injective f := by
    intro i j h
    have ht := congrArg Prod.fst h
    have hu := congrArg Prod.snd h
    exact C.distinct (Prod.ext ht (add_left_cancel hu))
  have he : Pᶜ.image f ⊆ (univ : Finset Bool) ×ˢ C.reach P x := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    have hh := C.mem P x (fun j => decide (j = i))
    rw [Code.key,join,point C.weight hi] at hh
    exact mem_product.mpr ⟨mem_univ _,hh⟩
  have hh := card_le_card he
  rwa [card_image_of_injective _ hi,card_product,card_univ,Fintype.card_bool] at hh

end

end Mettapedia.Combinatorics.WitnessRigidity.AddressMix
