import Mettapedia.Combinatorics.WitnessRigidity.BoundedRounds

/-!
# One partition with a hard upper bound on every filter size
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BoundedSelection
open Finset CrossRead SkipHosts
open scoped Classical

noncomputable section

variable {M B a d s j m : ℕ}

variable {Y : Type*}


abbrev Seat (B m : ℕ) := Fin B × Fin m
abbrev Round (B m : ℕ) := Equiv.Perm (Seat B m)

def block (e : Y ↪ Seat B m) (σ : Round B m) (b : Fin B) [Fintype Y] :=
  univ.filter (fun y => (σ (e y)).1 = b)

theorem block_size [Fintype Y] (e : Y ↪ Seat B m) (σ : Round B m) (b : Fin B) :
    (block e σ b).card ≤ m := by
  let f (y : Y) := (σ (e y)).2
  refine le_trans ?_ (show (univ : Finset (Fin m)).card ≤ m by simp)
  refine card_le_card_of_injOn f (fun _ _ => mem_univ _) ?_
  intro x hx y hy he
  exact e.injective (σ.injective (Prod.ext
    ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) he))

def seats (m : ℕ) (T : Finset (Fin B)) : Finset (Seat B m) := T ×ˢ univ

def miss (e : Y ↪ Seat B m) (S : Finset Y) :=
  (univ.powersetCard (S.card/2)).biUnion fun T : Finset (Fin B) =>
    insidePerms (S.map e) (seats m T)

theorem few_images {X : Type*} [DecidableEq X] (S : Finset Y) (f : Y → X)
    (h : ∀ i, (S.filter fun y => f y = i).card ≠ 1) :
    (S.image f).card ≤ S.card/2 := by
  have he : S.card = ∑ i ∈ S.image f, (S.filter fun y => f y = i).card :=
    card_eq_sum_card_fiberwise (f := f) fun _ hx => mem_image_of_mem _ hx
  have hh : ∑ _i ∈ S.image f, 2 ≤ S.card := by
    refine le_trans (sum_le_sum ?_) he.ge
    intro i hi
    obtain ⟨y,hy,hy'⟩ := mem_image.mp hi
    have := card_pos.mpr (show (S.filter fun y => f y = i).Nonempty from
      ⟨y,mem_filter.mpr ⟨hy,hy'⟩⟩)
    have hh := h i
    omega
  rw [sum_const,smul_eq_mul] at hh
  omega

theorem missed [Fintype Y] (e : Y ↪ Seat B m) (S : Finset Y)
    (σ : Round B m) (hs : S.card / 2 ≤ B)
    (h : ∀ b, (S ∩ block e σ b).card ≠ 1) : σ ∈ miss e S := by
  let f y := (σ (e y)).1
  have hf : (S.image f).card ≤ S.card/2 := by
    apply few_images
    intro b
    simpa [f,block,inter_filter] using h b
  obtain ⟨T,ht,hu,hh⟩ := exists_subsuperset_card_eq (subset_univ _) hf
    (by simpa using hs : S.card/2 ≤ (univ : Finset (Fin B)).card)
  refine mem_biUnion.mpr ⟨T,mem_powersetCard.mpr ⟨hu,hh⟩,
    mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  intro u h'
  obtain ⟨y,hy,rfl⟩ := mem_map.mp h'
  exact mem_product.mpr ⟨ht (mem_image_of_mem f hy),mem_univ _⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.BoundedSelection
