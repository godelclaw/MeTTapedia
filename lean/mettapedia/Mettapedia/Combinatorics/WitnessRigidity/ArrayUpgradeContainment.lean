import Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgradeChains

/-!
# Exact directed conflicts in a plane of chains
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgrade
open Finset
open scoped Classical

noncomputable section

open TwoFamilies

variable {F : Type} [Field F] [Fintype F] {h p r t u : ℕ}

variable {i j : Object F h} {V A B : Finset (Finset (Object F h))}


theorem ordered :
    (∀ T ∈ chains F h, i ∈ T → j ∈ T) ↔ i.1 = j.1 ∧ i.2 ≤ j.2 := by
  constructor
  · intro hs
    have hz := vertical_mem.mp (hs _ (vertical_in (i.1.1,i.2)) (vertical_mem.mpr ⟨rfl,le_rfl⟩))
    have hh := slope_mem.mp (hs _ (slope_in (0,i.1.2)) (slope_mem.mpr (by simp)))
    exact ⟨Prod.ext hz.1.symm (by simpa using hh.symm),hz.2⟩
  rintro ⟨he,hc⟩ T ht hi
  rcases mem_union.mp ht with ht|ht
  · obtain ⟨l,_,rfl⟩ := mem_image.mp ht
    rw [slope_mem,← he]
    exact slope_mem.mp hi
  obtain ⟨l,_,rfl⟩ := mem_image.mp ht
  rw [vertical_mem,← he]
  exact ⟨(vertical_mem.mp hi).1,(vertical_mem.mp hi).2.trans hc⟩

theorem chain_deficit : Deficit (chains F h) i j ↔ i.1 = j.1 ∧ i.2 < j.2 := by
  rw [deficit_iff,ordered]
  exact ⟨fun ⟨hn,he,hc⟩ => ⟨he,hc.lt_of_ne (fun hh => hn (Prod.ext he hh))⟩,
    fun ⟨he,hc⟩ => ⟨fun hh => hc.ne (congrArg Prod.snd hh),he,hc.le⟩⟩

theorem chain_meet (i j : Object F h) : ∃ T ∈ chains F h, i ∈ T ∧ j ∈ T := by
  by_cases hx : i.1.1 = j.1.1
  · exact ⟨_,vertical_in (j.1.1,0),vertical_mem.mpr ⟨hx,Fin.zero_le _⟩,
      vertical_mem.mpr ⟨rfl,Fin.zero_le _⟩⟩
  let a := (j.1.2-i.1.2)/(j.1.1-i.1.1)
  have he : a*(j.1.1-i.1.1) = j.1.2-i.1.2 :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm hx))
  refine ⟨_,slope_in (a,i.1.2-a*i.1.1),slope_mem.mpr ?_,slope_mem.mpr ?_⟩
  · dsimp
    ring
  change j.1.2 = a*j.1.1 + (i.1.2-a*i.1.1)
  linear_combination -he

theorem chain_recognizes (hp : Fintype.card F = p) :
    Recognizes (chains F h) (p*(h+1)) := by
  refine ⟨?_,chain_meet,chain_cap hp⟩
  intro i j he
  by_contra hn
  have hh := (chain_deficit.mp ⟨hn,he.subset⟩).2
  exact hh.not_ge (chain_deficit.mp ⟨Ne.symm hn,he.symm.subset⟩).2.le

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgrade
