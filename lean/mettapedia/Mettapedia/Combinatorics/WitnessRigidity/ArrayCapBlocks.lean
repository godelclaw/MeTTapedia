import Mettapedia.Combinatorics.WitnessRigidity.ArrayCapSpread

/-!
# A partition meeting the incidence lower bound for sparse conflicts
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayCap
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade ArrayBand

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}


theorem partition_sparse [Fintype I] (hv : Recognizes V k) (hu : 0 < u)
    (ht : Fintype.card I ≤ r*u) (hr : k*(sources V).card ≤ r) :
    ∃ f : I → Fin r, (∀ i j, Deficit V i j → f i ≠ f j) ∧
      ∀ x, (univ.filter fun i => f i = x).card ≤ u := by
  let S := (sources V).biUnion (cone V)
  have hc : S.card ≤ r := by
    apply card_biUnion_le.trans
    have hh := sum_le_sum (s := sources V) fun i _ => cone_size hv i
    rw [sum_const,smul_eq_mul,mul_comm] at hh
    exact hh.trans hr
  obtain ⟨f,hf,hg⟩ := spread S hc hu ht
  refine ⟨f,fun i j hd he => hd.1 (hf ?_ ?_ he),hg⟩
  · exact mem_biUnion.mpr ⟨i,mem_sources.mpr ⟨j,hd⟩,mem_filter.mpr ⟨mem_univ _,Subset.rfl⟩⟩
  · exact mem_biUnion.mpr ⟨i,mem_sources.mpr ⟨j,hd⟩,mem_filter.mpr ⟨mem_univ _,hd.2⟩⟩

def block (f : ↥S → Fin r) (x : Fin r) :=
  (univ.filter fun i => f i = x).image (fun i : ↥S => i.val)

theorem block_mem {f : ↥S → Fin r} {x : Fin r} :
    i ∈ block f x ↔ ∃ h : i ∈ S, f ⟨i,h⟩ = x := by
  constructor
  · intro hi
    obtain ⟨⟨j,hj⟩,hx,he⟩ := mem_image.mp hi
    change j = i at he
    subst j
    exact ⟨_,(mem_filter.mp hx).2⟩
  rintro ⟨hi,he⟩
  exact mem_image.mpr ⟨⟨i,hi⟩,mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩

theorem missed (f : ↥S → Fin r) (hr : 3 ≤ r) (i j : I) :
    ∃ x, i ∉ block f x ∧ j ∉ block f x := by
  let g (i : I) := if h : i ∈ S then f ⟨i,h⟩ else (⟨0,by omega⟩ : Fin r)
  have he {i : I} {x : Fin r} (hi : i ∈ block f x) : g i = x := by
    obtain ⟨h,hh⟩ := block_mem.mp hi
    rwa [show g i = f ⟨i,h⟩ by simp [g,h]]
  have hh : ({g i,g j} : Finset _).card < (univ : Finset (Fin r)).card := by
    have := card_insert_le (g i) ({g j} : Finset _)
    simp only [card_univ,card_singleton,Fintype.card_fin] at *
    omega
  obtain ⟨x,_,hx⟩ := exists_mem_notMem_of_card_lt_card hh
  exact ⟨x,fun hi => hx (mem_insert.mpr (.inl (he hi).symm)),
    fun hj => hx (mem_insert.mpr (.inr (mem_singleton.mpr (he hj).symm)))⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayCap
