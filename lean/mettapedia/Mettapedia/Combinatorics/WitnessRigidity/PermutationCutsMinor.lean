import Mettapedia.Combinatorics.WitnessRigidity.CutChainControls
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Logic.Equiv.Fintype

/-!
# Every tensor supported exactly on the permutations contains a full subset minor
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PermutationCuts
open Finset CutChain
open scoped Classical

variable {K I T : Type*} [Field K] [Fintype I] [DecidableEq I] [Fintype T]

noncomputable section

def Supported (F : (I → I) → K) : Prop :=
  ∀ x, F x ≠ 0 ↔ Function.Bijective x

omit [Fintype I] in
theorem realize {s t : Finset I} (h : s.card = t.card) :
    ∃ p : Equiv.Perm I, s.image p = t := by
  let e : ↥s ≃ ↥t := Fintype.equivOfCardEq (by simpa using h)
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair (fun x : ↥s => x.val)
    (fun x => (e x).val) Subtype.val_injective (Subtype.val_injective.comp e.injective)
  refine ⟨p,eq_of_subset_of_card_le (image_subset_iff.mpr ?_) ?_⟩
  · intro i hi
    have d : p i = (e ⟨i,hi⟩).val := hp ⟨i,hi⟩
    rw [d]
    exact (e ⟨i,hi⟩).property
  rw [card_image_of_injective _ p.injective,h]

omit [Fintype I] in
theorem agree {s : Finset I} {p q : Equiv.Perm I} (h : Function.Injective (joinAt s p q)) :
    s.image p = s.image q := by
  refine eq_of_subset_of_card_le (image_subset_iff.mpr ?_) ?_
  · intro i hi
    let j := q.symm (p i)
    have e : q j = p i := q.apply_symm_apply _
    refine mem_image.mpr ⟨j,?_,e⟩
    by_contra v
    have a : joinAt s p q i = joinAt s p q j := by simp [joinAt,hi,v,e]
    exact v (h a ▸ hi)
  rw [card_image_of_injective _ p.injective,card_image_of_injective _ q.injective]

theorem minor {F : (I → I) → K} (h : Supported F) (s : Finset I) :
    (Fintype.card I).choose s.card ≤ width F s := by
  let D := powersetCard s.card (univ : Finset I)
  have e (u : D) : s.card = u.val.card := (mem_powersetCard.mp u.property).2.symm
  choose p hp using fun u : D => realize (e u)
  let r : D → I → I := fun u => p u
  have eq : (flatten F s).submatrix r r = Matrix.diagonal (fun u => F (r u)) := by
    ext u v
    rw [Matrix.submatrix_apply,Matrix.diagonal_apply]
    change F (joinAt s (p u) (p v)) = _
    split
    next a =>
      subst v
      have b : joinAt s (p u) (p u) = (p u : I → I) := by ext; simp [joinAt]
      rw [b]
    next a =>
      by_contra b
      have d := agree ((h _).mp b).1
      rw [hp,hp] at d
      exact a (Subtype.ext d)
  have b := Matrix.rank_submatrix_le (flatten F s) r r
  have pos (u : D) : F (r u) ≠ 0 := (h _).mpr (p u).bijective
  rw [eq,Matrix.rank_diagonal] at b
  simpa [width,pos,D,card_powersetCard] using b

end

end Mettapedia.Combinatorics.WitnessRigidity.PermutationCuts
