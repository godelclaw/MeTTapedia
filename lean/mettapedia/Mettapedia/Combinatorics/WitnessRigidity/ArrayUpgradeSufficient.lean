import Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgradeRotation

/-!
# Matching the incidence lower bound by a cyclic allocation
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgrade
open Finset
open scoped Classical

noncomputable section

open TwoFamilies

variable {F : Type} [Field F] [Fintype F] {h p r t u : ℕ}

variable {i j : Object F h} {V A B : Finset (Finset (Object F h))}


theorem repaired {I : Type} {V A : Finset (Finset I)} (ha : Repairs V A)
    (i j : I) (hn : i ≠ j) : ∃ T, (T ∈ V ∨ T ∈ A) ∧ i ∈ T ∧ j ∉ T := by
  obtain ⟨T,ht,hm⟩ := repairs_iff.mp ha i j hn
  exact ⟨T,mem_union.mp ht,hm⟩

theorem chain_omits (hp : 3 ≤ Fintype.card F) (i j : Object F h) :
    ∃ T ∈ chains F h, i ∉ T ∧ j ∉ T := by
  have hh : ({i.1.1,j.1.1} : Finset F).card < (univ : Finset F).card := by
    have := card_insert_le i.1.1 ({j.1.1} : Finset F)
    rw [card_univ]
    simp only [card_singleton] at this
    omega
  obtain ⟨x,_,hx⟩ := exists_mem_notMem_of_card_lt_card hh
  exact ⟨_,vertical_in (x,0),
    fun ha => hx (mem_insert.mpr (Or.inl (vertical_mem.mp ha).1.symm)),
    fun ha => hx (mem_insert.mpr (Or.inr (mem_singleton.mpr (vertical_mem.mp ha).1.symm)))⟩

theorem chain_schedule (hp : Fintype.card F = p) (hr : h ≤ r) (hr' : 0 < r)
    (hc : p*h ≤ r*(h+1)) :
    ∃ A, Repairs (chains F h) A ∧ (∀ T ∈ A, T.card ≤ p*(h+1)) ∧ A.card ≤ r := by
  let f := fun b => shift h r b (F × F)
  refine ⟨(range r).image f,?_,?_,card_image_le.trans_eq (card_range _)⟩
  · intro i j hd
    obtain ⟨he,hlt⟩ := chain_deficit.mp hd
    have hi : i ∈ f (index i % r) :=
      shift_mem.mpr ⟨lt_of_lt_of_le hlt (Fin.le_last _),rfl⟩
    exact ⟨_,mem_image_of_mem f (mem_range.mpr (Nat.mod_lt _ hr')),hi,
      fun hj => hd.1 (shift_inj hr hi hj he)⟩
  intro T ht
  obtain ⟨b,_,rfl⟩ := mem_image.mp ht
  apply shift_cap hr'
  rw [Fintype.card_prod,hp,mul_assoc,mul_assoc,mul_comm (h+1)]
  exact Nat.mul_le_mul_left p hc

theorem chain_upper (hp : Fintype.card F = p) (hp' : 3 ≤ p)
    (hr : h ≤ r) (hr' : 0 < r) (hc : p*h ≤ r*(h+1)) :
    ∃ B, chains F h ⊆ B ∧ ArrayCovers B 2 ∧ (∀ T ∈ B, T.card ≤ p*(h+1)) ∧
      B.card ≤ (chains F h).card+r := by
  obtain ⟨A,ha,hw,hh⟩ := chain_schedule hp hr hr' hc
  have hn : 2 ≤ Fintype.card (Object F h) := by
    simp only [Object,Fintype.card_prod,hp,Fintype.card_fin]
    nlinarith [Nat.zero_le (p*p*h)]
  have he : Patterns (chains F h ∪ A) := by
    refine ⟨?_,?_,?_⟩
    · intro i j _
      obtain ⟨T,ht,hT⟩ := chain_meet i j
      exact ⟨_,mem_union_left _ ht,hT⟩
    · intro i j hn
      obtain ⟨T,ht,hm⟩ := repaired ha i j hn
      exact ⟨T,mem_union.mpr ht,hm⟩
    intro i j _
    obtain ⟨T,ht,hT⟩ := chain_omits (hp.symm ▸ hp') i j
    exact ⟨_,mem_union_left _ ht,hT⟩
  exact ⟨_,subset_union_left,he.covers hn,
    fun T ht => (mem_union.mp ht).elim (chain_cap hp T) (hw T),
    (card_union_le ..).trans (Nat.add_le_add_left hh _)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgrade
