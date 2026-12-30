import Mettapedia.Combinatorics.WitnessRigidity.AddressMixMass
import Mettapedia.Combinatorics.WitnessRigidity.PrimeTableView

/-!
# One baseline key plus the keys of single fresh bits
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrimeTable
open Finset CrossRead AddressMix
open scoped Classical

noncomputable section

variable {I X : Type} [AddCommGroup X] [Fintype I] {C : Code I X} {P : Finset I}
variable {p : ℕ} {x y : Bits I}

theorem reach_size (hz : ∀ i, C.weight i ≠ 0) (P : Finset I) (x : Bits I) :
    Pᶜ.card + 2 ≤ 2 * (C.reach P x).card := by
  let a := sumBits C.weight P x
  let f (i : I) := (C.tag i,a + C.weight i)
  have hi : Function.Injective f := by
    intro i j h
    have ht := congrArg Prod.fst h
    have hu := congrArg Prod.snd h
    exact C.distinct (Prod.ext ht (add_left_cancel hu))
  have ha : a ∈ C.reach P x := by
    have hh := C.mem P x (fun _ => false)
    rw [Code.key,join] at hh
    simpa [sumBits,a] using hh
  have he : Pᶜ.image f ⊆ (univ : Finset Bool) ×ˢ (C.reach P x).erase a := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    have hh := C.mem P x (fun j => decide (j = i))
    rw [Code.key,join,point C.weight hi] at hh
    exact mem_product.mpr ⟨mem_univ _,mem_erase.mpr ⟨by simp [f,hz],hh⟩⟩
  have hh := card_le_card he
  rw [card_image_of_injective _ hi,card_product,card_univ,Fintype.card_bool] at hh
  have := card_erase_add_one ha
  omega

theorem room (hp : 3 < p) (hz : ∀ i, C.weight i ≠ 0) (P : Finset I) (x : Bits I) :
    2^Pᶜ.card * p^2 ≤ p^((C.reach P x).card+1) := by
  have hh := reach_size hz P x
  let n := (C.reach P x).card - 1
  have he : Pᶜ.card ≤ 2*n := by unfold n;omega
  have hd : n + 2 = (C.reach P x).card + 1 := by unfold n;omega
  rw [← hd,pow_add]
  apply Nat.mul_le_mul_right
  apply (Nat.pow_le_pow_right (by decide : 0 < 2) he).trans
  rw [pow_mul]
  exact Nat.pow_le_pow_left (by omega) _

end

end Mettapedia.Combinatorics.WitnessRigidity.PrimeTable
