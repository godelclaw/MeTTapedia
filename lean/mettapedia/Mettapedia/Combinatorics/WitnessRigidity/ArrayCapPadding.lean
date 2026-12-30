import Mettapedia.Combinatorics.WitnessRigidity.ArrayCapPairs

/-!
# An extremal pair cover can spend the entire budget with distinct rows
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayCap
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade ArrayBand

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}


theorem determine (hv : Recognizes V k)
    (h : ∀ T ∈ V, i ∈ T ↔ j ∈ T) : i = j := by
  apply hv.inj
  ext T
  rw [column_mem,column_mem]
  exact h _ T.property

theorem enlarge (hv : Recognizes V k) (hs : V ⊆ A) (ha : ∀ T ∈ A, T.card ≤ k) :
    Recognizes A k := by
  refine ⟨?_,?_,ha⟩
  · intro i j he
    apply determine hv
    intro T ht
    let x : ↥A := ⟨T,hs ht⟩
    change i ∈ x.val ↔ j ∈ x.val
    rw [← column_mem,← column_mem,he]
  intro i j
  obtain ⟨T,ht,hh⟩ := hv.meets i j
  exact ⟨_,hs ht,hh⟩

theorem padded (hk : 2 ≤ k) (hn : 2 ≤ largest m k) :
    ∃ (I : Type) (_ : Fintype I) (V : Finset (Finset I)), Fintype.card I = largest m k ∧
      Recognizes V k ∧ V.card = m := by
  obtain ⟨I,_,V,he,hv,hm⟩ := maximal m k
  let A := univ.filter fun T : Finset I => T.card ≤ k
  have ha : V ⊆ A := fun _ h => mem_filter.mpr ⟨mem_univ _,hv.small _ h⟩
  have hc : m ≤ A.card := by
    by_contra! h
    have hh := room (I := I) hk
    rw [he] at hh
    have := (possible_pairs (by omega : 3 ≤ largest m k+1) hk (hh.trans h.le)).le
    omega
  obtain ⟨B,hs,hb,he'⟩ := exists_subsuperset_card_eq ha hm hc
  exact ⟨I,inferInstance,B,he,enlarge hv hs (fun _ ht => (mem_filter.mp (hb ht)).2),he'⟩

theorem no_universal [Fintype I] (hv : Recognizes V k)
    (hk : 2 ≤ k) (hd : Dense k V.card (Fintype.card I)) (i : I) :
    ∃ T ∈ V, i ∉ T := by
  by_contra! h
  have hh : (univ : Finset I) ⊆ insert i (sources V) := by
    intro j _
    by_cases he : j = i
    · exact mem_insert.mpr (.inl he)
    exact mem_insert.mpr (.inr (mem_sources.mpr ⟨i,deficit_iff.mpr ⟨he,fun _ ht _ => h _ ht⟩⟩))
  have hs := (card_le_card hh).trans (card_insert_le ..)
  rw [card_univ] at hs
  have hf := hd.few hk hv
  have he : 6 ≤ k*(k+1) := by nlinarith
  have := Nat.mul_le_mul_right (sources V).card he
  have := hd.1
  have : 4*2*6 ≤ 4*k*(k*(k+1)) := Nat.mul_le_mul (Nat.mul_le_mul_left 4 hk) he
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayCap
