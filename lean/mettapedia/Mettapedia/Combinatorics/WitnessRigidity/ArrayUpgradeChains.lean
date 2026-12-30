import Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgradeUniform

/-!
# Replacing each point of an affine plane by a chain
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgrade
open Finset
open scoped Classical

noncomputable section

open TwoFamilies

variable {F : Type} [Field F] [Fintype F] {h p r t u : ℕ}


abbrev Object (F : Type) (h : ℕ) := (F × F) × Fin (h+1)

def slopeRow (h : ℕ) (l : F × F) : Finset (Object F h) :=
  univ.filter fun i => i.1.2 = l.1 * i.1.1 + l.2

def vertical (l : F × Fin (h+1)) : Finset (Object F h) :=
  univ.filter fun i => i.1.1 = l.1 ∧ l.2 ≤ i.2

def chains (F : Type) [Field F] [Fintype F] (h : ℕ) :=
  univ.image (slopeRow (F := F) h) ∪ univ.image (vertical (F := F) (h := h))

variable {i j : Object F h}

theorem slope_mem {l : F × F} : i ∈ slopeRow h l ↔ i.1.2 = l.1 * i.1.1 + l.2 := by
  simp [slopeRow]

omit [Field F] in
theorem vertical_mem {l : F × Fin (h+1)} : i ∈ vertical l ↔ i.1.1 = l.1 ∧ l.2 ≤ i.2 := by
  simp [vertical]

theorem slope_in (l : F × F) : slopeRow h l ∈ chains F h :=
  mem_union_left _ (mem_image_of_mem _ (mem_univ _))

theorem vertical_in (l : F × Fin (h+1)) : vertical l ∈ chains F h :=
  mem_union_right _ (mem_image_of_mem _ (mem_univ _))

theorem chain_size (hp : Fintype.card F = p) :
    (chains F h).card ≤ p^2+p*(h+1) := by
  apply (card_union_le ..).trans
  apply (Nat.add_le_add (card_image_le ..) (card_image_le ..)).trans
  simp [Fintype.card_prod,hp,pow_two]

theorem chain_cap (hp : Fintype.card F = p) :
    ∀ T ∈ chains F h, T.card ≤ p*(h+1) := by
  intro T ht
  rcases mem_union.mp ht with ht|ht
  · obtain ⟨l,_,rfl⟩ := mem_image.mp ht
    let f : Object F h → F × Fin (h+1) := fun i => (i.1.1,i.2)
    have hi : Set.InjOn f (slopeRow h l) := by
      intro i hi j hj he
      have hx := congrArg Prod.fst he
      have hy : i.1.2 = j.1.2 := by
        rw [slope_mem.mp hi,slope_mem.mp hj,show i.1.1 = j.1.1 from hx]
      exact Prod.ext (Prod.ext hx hy) (congrArg (@Prod.snd F (Fin (h+1))) he)
    rw [← card_image_of_injOn hi]
    simpa [Fintype.card_prod,hp] using card_le_univ ((slopeRow h l).image f)
  obtain ⟨l,_,rfl⟩ := mem_image.mp ht
  let f : Object F h → F × Fin (h+1) := fun i => (i.1.2,i.2)
  have hi : Set.InjOn f (vertical l) := by
    intro i hi j hj he
    have hx := (vertical_mem.mp hi).1.trans (vertical_mem.mp hj).1.symm
    exact Prod.ext (Prod.ext hx (congrArg Prod.fst he)) (congrArg (@Prod.snd F (Fin (h+1))) he)
  rw [← card_image_of_injOn hi]
  simpa [Fintype.card_prod,hp] using card_le_univ ((vertical l).image f)

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgrade
