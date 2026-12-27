import Mettapedia.Combinatorics.WitnessRigidity.RootPackingTwin

/-!
# The two gateways always leave enough supply
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RootPacking
open Finset
open scoped Classical

variable {X I : Type*}

noncomputable section

open Twin
variable {m : ℕ} {J : Finset (Option Bool)} {D : Finset (Site m)} {b : Bool}

theorem Twin.gateway (hd : Fault Sum.inl J D) (hb : some b ∈ J) (c : Bool) :
    (Sum.inr (Sum.inl c) : Site m) ∈ pool Sum.inl arc J D :=
  (Draw.start Sum.inl_injective arc hd hb).next (by simp) trivial

theorem Twin.leaf (hd : Fault Sum.inl J D) (hn : none ∈ J) (y : Bool × Fin m) :
    (Sum.inr (Sum.inr y) : Site m) ∈ pool Sum.inl arc J D :=
  (Draw.start Sum.inl_injective arc hd hn).next (by simp) trivial

theorem Twin.supply (m : ℕ) : Supply Sum.inl (arc (m := m)) (sizes m) := by
  intro J D hd
  rw [sum_sizes]
  by_cases hb : ∃ b, some b ∈ J
  · obtain ⟨b,hb⟩ := hb
    by_cases hn : none ∈ J
    · have h₀ : ∑ i ∈ J, demand m i ≤ ∑ i, demand m i :=
        sum_le_sum_of_subset (subset_univ _)
      rw [total,← card_univ] at h₀
      refine le_trans (Nat.add_le_add_left h₀ _) (pool_count hd _ ?_)
      rintro (c|y) _
      · exact gateway hd hb c
      · exact leaf hd hn y
    obtain ⟨c,hc⟩ := wide hd hn
    have hc' := (pool_mem.mp (gateway hd hb c)).resolve_left hc
    let T := univ.image (fun i : Fin m => (c,i))
    let S : Finset (Payload m) := univ.disjSum T
    have hh : ∑ i ∈ J, demand m i ≤ ∑ i ∈ twins, demand m i :=
      sum_le_sum_of_subset (Twin.subset hn)
    have h₀ : ∑ i ∈ J, demand m i ≤ S.card := by
      rw [combined] at hh
      have ht : T.card = m := by
        unfold T
        rw [card_image_of_injective _ (fun x y h => (Prod.mk.inj h).2)]
        simp
      simp only [S,card_disjSum,ht,card_univ,Fintype.card_bool]
      omega
    refine le_trans (Nat.add_le_add_left h₀ _) (pool_count hd _ ?_)
    rintro (d|y) hy
    · exact gateway hd hb d
    · have he : y ∈ T := by simpa [S] using hy
      obtain ⟨i,_,rfl⟩ := mem_image.mp he
      exact hc'.next (by simp) rfl
  · have hh : J ⊆ {none} := by
      rintro (_|c) hj
      · simp
      · exact False.elim (hb ⟨c,hj⟩)
    have hn : none ∈ J := by
      obtain ⟨i,hi⟩ := card_pos.mp (Nat.zero_lt_of_lt hd.1)
      exact mem_singleton.mp (hh hi) ▸ hi
    let S : Finset (Payload m) := (∅ : Finset Bool).disjSum univ
    have h₀ : ∑ i ∈ J, demand m i ≤ S.card := by
      refine (sum_le_sum_of_subset (f := demand m) hh).trans ?_
      simp [demand,S]
      omega
    refine le_trans (Nat.add_le_add_left h₀ _) (pool_count hd _ ?_)
    rintro (c|y) hy
    · simp [S] at hy
    · exact leaf hd hn y

end

end Mettapedia.Combinatorics.WitnessRigidity.RootPacking
