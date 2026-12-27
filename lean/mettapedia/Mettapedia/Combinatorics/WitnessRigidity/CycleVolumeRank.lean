import Mettapedia.Combinatorics.WitnessRigidity.CycleVolumeInduction

/-!
# Full row count forces large witness width and large rank
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CycleVolume
open Finset DynamicCover Profile MenuForce ForestCut DistinctGraph
open scoped Classical

variable {V : Type*} {s t : Finset V} {u v w : V} {p q l : List V}
variable {O : Colour → Colour → Prop} {a b : Colour} {E : V → V → Prop}
variable {B : ℕ}

open Priced SpokeFit

variable {U : Type} [Fintype U] {G : U → U → Prop}
variable (sym : Std.Symm G) (irr : ∀ i, ¬G i i) (i j : ℕ)
variable (full : (corona G sym irr i j).count = 3^Fintype.card U)

theorem isolates (f : Family Exclusion (univ : Finset U))
    (ok : ∀ z, Legal G univ (f.word z)) :
    f.size ≤ freeWidth (corona G sym irr i j).relation univ := by
  have pair (u v : f.I) :
      (corona G sym irr i j).relation (pad i (f.test u)) (pad j (f.word v)) ↔ u = v := by
    rw [corona_row]
    have legal : Proper G (f.word v) := fun _ _ e => ok v _ (mem_univ _) _ (mem_univ _) e
    change Row G (f.test u) (f.word v) ↔ _
    rw [← f.diag]
    simp [Accept,Row,legal,Exclusion]
  let e := (Fintype.equivFin f.I).symm
  apply free_iff.mpr
  refine ⟨fun a => pad i (f.test (e a)),fun b => pad j (f.word (e b)),?_,
    fun _ => mem_univ _,fun _ => (pair _ _).mpr rfl,?_⟩
  · intro a b eq
    apply e.injective
    apply (pair (e a) (e b)).mp
    rw [show pad i (f.test (e a)) = pad i (f.test (e b)) from eq]
    exact (pair _ _).mpr rfl
  intro a b _ hit
  exact e.injective ((pair _ _).mp hit)

theorem volume (f : Family Eq (univ : Finset U))
    (ok : ∀ z, Legal G univ (f.word z)) : f.size ≤ hits (Proper G) := by
  have legal (z) : Proper G (f.word z) := fun _ _ e => ok z _ (mem_univ _) _ (mem_univ _) e
  have inj : Function.Injective f.word := by
    intro x y eq
    apply (f.diag x y).mp
    rw [← eq]
    exact (f.diag _ _).mpr rfl
  have sub : univ.image f.word ⊆ univ.filter (Proper G) := by
    intro _ h
    obtain ⟨z,_,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨mem_univ _,legal z⟩
  have le := card_le_card sub
  rw [card_image_of_injective _ inj,card_univ] at le
  unfold hits Family.size
  convert le using 1

include full

theorem free : 12^Fintype.card U ≤ freeWidth (corona G sym irr i j).relation univ ^ 4 := by
  obtain ⟨h,bip⟩ := (ListBranch.maximum sym irr i j).mp full
  obtain ⟨f,size,good⟩ := provide lists h sym irr bip univ
  rw [card_univ] at size
  exact size.trans (Nat.pow_le_pow_left (isolates sym irr i j f good) _)

theorem rank (K : Type*) [Field K] :
    12^Fintype.card U ≤ (corona G sym irr i j).cost K ^ 4 :=
  (free sym irr i j full).trans
    (Nat.pow_le_pow_left (MenuForce.compare (fits_table K _)) _)

theorem nonbinary {K : Type*} [Field K] (two : (2:K) ≠ 0) :
    2^Fintype.card U ≤ (corona G sym irr i j).cost K := by
  obtain ⟨h,bip⟩ := (ListBranch.maximum sym irr i j).mp full
  obtain ⟨f,size,good⟩ := provide singletons h sym irr bip univ
  rw [card_univ,show 16 = (2:ℕ)^4 by decide,← pow_mul,mul_comm, pow_mul] at size
  rw [exact_cost sym irr i j two]
  exact (le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (Nat.zero_le _) size).trans
    (volume f good)

end Mettapedia.Combinatorics.WitnessRigidity.CycleVolume
