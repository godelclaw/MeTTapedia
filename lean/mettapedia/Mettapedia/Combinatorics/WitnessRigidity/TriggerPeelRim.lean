import Mettapedia.Combinatorics.WitnessRigidity.TriggerSlackSum

/-!
# Charging the inner boundary to the zero-hit deficit
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
open Finset Rigidity
open scoped Classical

noncomputable section

variable {I : Type} {S T U E R : Finset I} {i j : I}
variable {x : Pair I} {F G : Finset (Finset I)} {H : Finset I → Prop}

variable {V : Finset (Finset I)} {L : Finset I} {P Q D : Finset I} {A B C J X Y : Finset I}


def Uses (F : Finset (Finset I)) (S : Finset I) := ∀ i ∈ S, ∃ D ∈ F, i ∈ D

theorem Uses.no_singleton (h : Uses F S) (he : E ∈ stopped S F) : 2 ≤ E.card := by
  obtain ⟨hne,hs,hh⟩ := mem_stopped.mp he
  have hc : 0 < E.card := card_pos.mpr (nonempty_iff_ne_empty.mpr hne)
  by_contra hn
  obtain ⟨i,rfl⟩ := card_eq_one.mp (show E.card = 1 by omega)
  obtain ⟨D,hd,hi⟩ := h i (singleton_subset_iff.mp hs)
  have he : i ∈ hits F {i} := hit.mpr
    ⟨D,hd,inter_eq_left.mpr (singleton_subset_iff.mpr hi)⟩
  exact notMem_empty _ (hh ▸ he)

theorem rim_charge (hf : F ⊆ S.powerset) :
    (rim S (peelable S F)).card ≤
      slackAt F S + (dependentFixed S (stopped S F)).card := by
  have ha := fixed_card hf
  have hb := stable_count S (stopped S F)
  rw [slackAt,induces_all hf,peelable]
  omega

theorem rim_weighted (hf : F ⊆ S.powerset) {k : ℕ} (hk : ∀ E ∈ stopped S F, k ≤ E.card) :
    (k - 1) * (rim S (peelable S F)).card ≤ k * slackAt F S := by
  have hh := Nat.mul_le_mul_left k (rim_charge hf)
  rw [Nat.mul_add] at hh
  have := rim_pack S (stopped S F) hk
  unfold peelable at *
  rw [Nat.sub_mul,one_mul]
  omega

theorem boundary_defect (hf : F ⊆ S.powerset) (hu : Uses F S) :
    (rim S (peelable S F)).card ≤ 2 * defect S F := by
  have hh := rim_weighted hf (k := 2) fun _ he => hu.no_singleton he
  have := top_slack hf
  rw [slackAt,induces_all hf] at hh
  omega

theorem peel_full (hf : F ⊆ S.powerset) (hu : Uses F S)
    (h : (peelable S F).card = F.card) : F = S.powerset := by
  have hh := rim_weighted hf (k := 2) fun _ he => hu.no_singleton he
  rw [slackAt,induces_all hf,h] at hh
  have hz : rim S (peelable S F) = ∅ := card_eq_zero.mp (by omega)
  have he : Independent (stopped S F) ∅ :=
    fun _ he hu => (mem_stopped.mp he).1 (subset_empty.mp hu)
  have hl : ∀ T ⊆ S, T ∈ peelable S F := by
    intro T ht
    induction T using Finset.induction_on with
    | empty => exact mem_inside.mpr ⟨empty_subset _,he⟩
    | @insert i T _ ih =>
      have hh := ih ((subset_insert i T).trans ht)
      by_contra hn
      have hw : T ∈ rim S (peelable S F) :=
        mem_rim.mpr ⟨hh,i,ht (mem_insert_self _ _),.inl hn⟩
      exact notMem_empty _ (hz ▸ hw)
  exact eq_of_subset_of_card_le hf (h ▸ card_le_card (fun _ ht => hl _ (mem_powerset.mp ht)))

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
