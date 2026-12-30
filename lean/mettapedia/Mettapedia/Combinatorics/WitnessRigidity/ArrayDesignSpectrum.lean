import Mettapedia.Combinatorics.WitnessRigidity.ArrayDesignCosets

/-!
# The nonzero field elements as a palette of regular difference classes
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayDesign
open Finset
open scoped Classical

noncomputable section

variable {F I J : Type} [Field F] [Fintype F]
variable {A C T U : Finset F} {x y a b u t : F}
variable {p q r n m d e k l v : ℕ} {S : Finset I}
variable {g w z : F}


theorem Wheel.power (h : Wheel e l g) (hz : z ≠ 0) : ∃ i : ℕ, g^i = z := by
  let S := (range (orderOf g)).image (g ^ ·)
  have he : S = univ.erase 0 := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr fun i _ =>
      mem_erase.mpr ⟨pow_ne_zero i h.ne,mem_univ _⟩) ?_
    have hi : Set.InjOn (g ^ ·) ↑(range (orderOf g)) :=
      fun _ hi _ hj => pow_injOn_Iio_orderOf (mem_range.mp hi) (mem_range.mp hj)
    rw [card_erase_of_mem (mem_univ _),card_univ,card_image_of_injOn hi,
      card_range,h.size,h.period,Nat.add_sub_cancel]
  have : z ∈ S := he.symm ▸ mem_erase.mpr ⟨hz,mem_univ _⟩
  obtain ⟨i,_,hh⟩ := mem_image.mp this
  exact ⟨i,hh⟩

theorem Wheel.complete (h : Wheel e l g) (hz : z ≠ 0) :
    ∃ i : Fin e, z ∈ orbit l (g^e) (g^i.val) := by
  obtain ⟨i,rfl⟩ := h.power hz
  have := h.half
  refine ⟨⟨i%e,Nat.mod_lt _ h.index⟩,mem_image.mpr
    ⟨i/e % (2*l),mem_range.mpr (Nat.mod_lt _ (by omega)),?_⟩⟩
  change (g^e)^(i/e % (2*l))*g^(i%e) = g^i
  rw [← pow_eq_pow_mod _ h.turn,← pow_mul,← pow_add,Nat.div_add_mod]

theorem Wheel.template (h : Wheel e l g) (color : I → I → ℕ)
    (hs : ∀ i j, color i j = color j i) :
    Template (4*e) (fun i j => orbit l (g^e) (g^(color i j))) := by
  refine ⟨fun i j => h.regular (pow_ne_zero _ h.ne),?_⟩
  intro i j z hz
  rw [hs j i]
  exact h.neg hz

theorem Wheel.realize (h : Wheel e l g)
    (hp : S.card*(4*e)^(2*S.card+2) < Fintype.card F)
    (color : I → I → ℕ) (hs : ∀ i j, color i j = color j i) :
    ∃ f : I → F, Set.InjOn f S ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      ∀ z ∈ orbit l (g^e) (g^(color i j)),
      ∃ k : Fin l, z = (g^e)^k.val*(f j - f i) ∨ -z = (g^e)^k.val*(f j - f i) := by
  have := h.index
  obtain ⟨f,hi,hh⟩ := (h.template color hs).realize (by omega) hp
  exact ⟨f,hi,fun i ha j hb hn _ hz =>
    h.signed (pow_ne_zero _ h.ne) hz (hh i ha j hb hn)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayDesign
