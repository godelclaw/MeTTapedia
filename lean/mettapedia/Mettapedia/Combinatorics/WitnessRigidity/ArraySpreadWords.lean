import Mettapedia.Combinatorics.WitnessRigidity.ArraySpreadIteration

/-!
# Pairing color words so that at most one word sees zero
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArraySpread
open Finset Module
open scoped Classical

noncomputable section

variable {I J K : Type} {S T U V W X Y : Finset J} {i j : I} {x y : J}
variable {d n m t k r a b h l q p u v s : ℕ} {G H A B : Finset I} {Z F : I → Finset J}


variable [NeZero b] {f g : J → Fin b}


def single (j : Fin t) (b : ℕ) [NeZero b] :=
  univ.filter fun w : Fin t → Fin b => w j = 0

def touched (t b : ℕ) [NeZero b] := univ.filter fun w : Fin t → Fin b => ∃ j, w j = 0

theorem single_le (j : Fin t) : b*(single j b).card ≤ Fintype.card (Fin t → Fin b) := by
  let e : Fin b × (↥(single j b)) → (Fin t → Fin b) := fun p => Function.update p.2.val j p.1
  have he : Function.Injective e := by
    rintro ⟨x,f⟩ ⟨y,g⟩ hh
    change Function.update f.val j x = Function.update g.val j y at hh
    refine Prod.ext (by simpa using congrFun hh j) (Subtype.ext ?_)
    funext k
    by_cases h : k = j
    · exact h.symm ▸ ((mem_filter.mp f.property).2.trans (mem_filter.mp g.property).2.symm)
    simpa [h] using congrFun hh k
  simpa only [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] using
    Fintype.card_le_of_injective e he

theorem touched_le (hb : 2*t ≤ b) :
    2*(touched t b).card ≤ Fintype.card (Fin t → Fin b) := by
  have hs : touched t b ⊆ univ.biUnion (fun j : Fin t => single j b) := by
    intro w hw
    obtain ⟨j,hj⟩ := (mem_filter.mp hw).2
    exact mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  have hl := (card_le_card hs).trans card_biUnion_le
  have he := sum_le_sum (s := (univ : Finset (Fin t))) fun j _ => single_le (b := b) j
  rw [← mul_sum,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at he
  apply Nat.le_of_mul_le_mul_left _ (NeZero.pos b)
  rw [mul_left_comm]
  exact (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ hl).trans he)).trans
    (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hb)

theorem word_pairing (hb : 2*t ≤ b) :
    ∃ π : Equiv.Perm (Fin t → Fin b), ∀ w, (∃ i, w i = 0) → ¬ ∃ j, π w j = 0 := by
  have hh : (touched t b).card ≤ (touched t b)ᶜ.card := by
    rw [card_compl]
    have := touched_le hb
    omega
  obtain ⟨W,hw,hc⟩ := exists_subset_card_eq hh
  obtain ⟨π,hπ⟩ := Equiv.Perm.exists_map_finset_eq _ _ hc.symm
  refine ⟨π,fun w h h' => ?_⟩
  have hp : π w ∈ (touched t b).map π.toEmbedding :=
    mem_map.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
  rw [hπ] at hp
  exact mem_compl.mp (hw hp) (mem_filter.mpr ⟨mem_univ _,h'⟩)

end

end Mettapedia.Combinatorics.WitnessRigidity.ArraySpread
