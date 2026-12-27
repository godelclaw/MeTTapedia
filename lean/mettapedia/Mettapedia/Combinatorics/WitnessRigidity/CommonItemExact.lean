import Mettapedia.Combinatorics.WitnessRigidity.CommonItemEarliest
import Mettapedia.Combinatorics.WitnessRigidity.CommonItemExpansion

/-!
# Exact costs with arbitrary local tests and with arbitrary field coefficients
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CommonItem
open Finset
open scoped Classical

variable {I J U : Type*} [Fintype I] [Fintype U]
  {A : J → I → Letter U → Prop} {t : Finset J}

def Count (R : Input I U → Prop) (unique : Prop) (n : ℕ) :=
  ∃ L : Fin n → I → Letter U → Prop,
    Covers R univ univ L ∧ (unique → Tiles R univ univ L)

omit [Fintype U] in
theorem label [Fintype J] {R : Input I U → Prop} {u : Prop} (c : Covers R univ univ A)
    (h : u → Tiles R univ univ A) : Count R u (Fintype.card J) := by
  let e := (Fintype.equivFin J).symm
  have g : Covers R univ univ (A ∘ e) := by
    constructor
    intro x hx
    rw [c.right _ hx]
    constructor
    · rintro ⟨j,_,hj⟩
      exact ⟨e.symm j,mem_univ _,by simpa only [On,Function.comp_apply,Equiv.apply_symm_apply] using hj⟩
    rintro ⟨j,_,hj⟩
    exact ⟨e j,mem_univ _,hj⟩
  refine ⟨_,g,fun a => ⟨g,?_⟩⟩
  intro x hx j _ k _ hj hk
  exact e.injective ((h a).unique x hx _ (mem_univ _) _ (mem_univ _) hj hk)

theorem cover_exact [Nontrivial I] :
    IsLeast {n | Count (hit (I := I) (U := U)) False n} (Fintype.card U) := by
  refine ⟨label hit_upper False.elim,?_⟩
  rintro n ⟨_,c,_⟩
  simpa using hit_lower c

theorem reject_exact [LinearOrder I] (u : Prop) :
    IsLeast {n | Count (miss (I := I) (U := U)) u n}
      (Fintype.card I ^ Fintype.card U) := by
  refine ⟨?_,?_⟩
  · rw [← Fintype.card_fun]
    exact label miss_upper.toCovers (fun _ => miss_upper)
  rintro n ⟨_,c,_⟩
  simpa using miss_lower c

theorem two_exact [LinearOrder I] [Nontrivial I] :
    IsLeast {n | Count (hit (I := I) (U := Bool)) True n} (Fintype.card I + 1) := by
  refine ⟨?_,?_⟩
  · rw [← two_tickets]
    exact label hit_partition.toCovers (fun _ => hit_partition)
  rintro n ⟨_,_,p⟩
  simpa using disjoint_lower (m := 1) Fintype.card_bool (p trivial)

theorem field_cost (K : Type*) [Field K] [Nontrivial I] :
    IsLeast {n | Decomposes K (hit (I := I) (U := U)) n} (2 ^ Fintype.card U - 1) ∧
    IsLeast {n | Decomposes K (miss (I := I) (U := U)) n} (2 ^ Fintype.card U) := by
  exact ⟨⟨hit_rank_upper K,fun _ => hit_rank_lower⟩,
    ⟨miss_rank_upper K,fun _ => miss_rank_lower⟩⟩

end Mettapedia.Combinatorics.WitnessRigidity.CommonItem
