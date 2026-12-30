import Mettapedia.Combinatorics.WitnessRigidity.TriggerPeelPrice

/-!
# Full eluder rank, adjustable prices and the size of the peeling family
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
open Finset Rigidity
open scoped Classical

noncomputable section

variable {I : Type} {S T U E R : Finset I} {i j : I}
variable {x : Pair I} {F G : Finset (Finset I)} {H : Finset I → Prop}

variable {V : Finset (Finset I)} {L : Finset I} {P Q D : Finset I} {A B C J X Y : Finset I}


open Priced Eluder

theorem peel_prices :
    Y ∈ peelable S F ↔ Y ⊆ S ∧ ∃ p : I → ℕ, Private (distinguishes F) (Priced.fixed p) Y := by
  constructor
  · intro h
    obtain ⟨p,hp⟩ := sequence_iff.mp (full_sequence h)
    obtain ⟨T,ht,hc,hpriv⟩ := le_width_iff.mp hp
    exact ⟨(mem_inside.mp h).1,p,eq_of_subset_of_card_le ht hc.ge ▸ hpriv⟩
  rintro ⟨hs,p,hp⟩
  exact private_peels hs hp

theorem peel_rank :
    Y ∈ peelable S F ↔ Y ⊆ S ∧ Eluder.rank (oracles F) Y = Y.card := by
  constructor
  · intro h
    exact ⟨(mem_inside.mp h).1,le_antisymm (bounded _ _) (full_sequence h).le⟩
  rintro ⟨hs,h⟩
  have he : Sequence (oracles F) (fun _ => false) Y Y.card := h ▸ attained _ _ _
  obtain ⟨p,hp⟩ := sequence_iff.mp he
  obtain ⟨T,ht,hc,hpriv⟩ := le_width_iff.mp hp
  exact peel_prices.mpr ⟨hs,p,eq_of_subset_of_card_le ht hc.ge ▸ hpriv⟩

theorem rank_maximum (S : Finset I) (F : Finset (Finset I)) :
    IsGreatest {m | ∃ Y ∈ peelable S F, Y.card = m} (Eluder.rank (oracles F) S) := by
  constructor
  · obtain ⟨p,hp⟩ := sequence_iff.mp (attained (oracles F) (fun _ => false) S)
    obtain ⟨Y,hy,hc,hpriv⟩ := le_width_iff.mp hp
    exact ⟨Y,private_peels hy hpriv,hc⟩
  rintro _ ⟨Y,hy,rfl⟩
  exact ((full_sequence hy).mono (mem_inside.mp hy).1).le

theorem full_rank_count (hf : F ⊆ S.powerset) :
    F.card ≤ (S.powerset.filter fun Y => Eluder.rank (oracles F) Y = Y.card).card ∧
    ((S.powerset.filter fun Y => Eluder.rank (oracles F) Y = Y.card).card = F.card ↔
      ∃ R ⊆ S, F = R.powerset) := by
  have he : S.powerset.filter (fun Y => Eluder.rank (oracles F) Y = Y.card) =
      peelable S F := by
    ext Y
    rw [peel_rank,mem_filter,mem_powerset]
  rw [he]
  exact ⟨peel_bound hf,peel_exact hf⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
