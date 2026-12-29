import Mettapedia.Combinatorics.WitnessRigidity.LabelBoundary

/-!
# Pair separation excludes the unique type of obstruction at equality
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

variable {K Y L : Type*} {F : K → Finset Y} {d : Y}
variable {J U : Finset K} {q n : ℕ}

variable [Fintype K]

theorem Parts.covers (hp : Parts F q) (x : Y) : ∃ j, x ∈ F j ∧ (F j).card = q := by
  obtain ⟨j,hj,he⟩ := hp x
  exact ⟨j,mem_incident.mp (by simp [he]),hj⟩

theorem Parts.mem (hp : Parts F q) {j : K} (hd : d ∈ F j) :
    (F j).card = q ∧ incident F d = {j} := by
  obtain ⟨k,hk,he⟩ := hp d
  have hh := mem_incident.mpr hd
  rw [he,mem_singleton] at hh
  exact hh.symm ▸ And.intro hk he

theorem Parts.conflict (hp : Parts F q) [Nonempty Y] (hq : 2 ≤ q) :
    ¬ Function.Injective (incident F) := by
  obtain ⟨j,hd,hj⟩ := hp.covers (Classical.arbitrary Y)
  obtain ⟨x,hx,y,hy,hn⟩ := one_lt_card.mp (show 1 < (F j).card by omega)
  exact fun hi => hn (hi ((hp.mem hx).2.trans (hp.mem hy).2.symm))

theorem Parts.obstruct [Fintype L] (hp : Parts F (Fintype.card L)) (f : Y → L) (d : Y) :
    ¬ Complete f F d := by
  obtain ⟨j,hd,hj⟩ := hp.covers d
  exact fun h => (obstruction h hd).not_ge hj.le

variable [Fintype Y]

theorem Parts.uniform (hp : Parts F q) (he : Fintype.card K * q ≤ Fintype.card Y) :
    Fintype.card K * q = Fintype.card Y ∧ ∀ j, (F j).card = q := by
  have hl (j : K) : (F j).card ≤ q := by
    rcases (F j).eq_empty_or_nonempty with h|⟨d,h⟩
    · simp [h]
    exact (hp.mem h).1.le
  have hu : univ ⊆ univ.biUnion F := by
    intro x _
    obtain ⟨j,hj,_⟩ := hp.covers x
    exact mem_biUnion.mpr ⟨j,mem_univ _,hj⟩
  have hb := (card_le_card hu).trans card_biUnion_le
  rw [card_univ] at hb
  have hc : ∑ _ : K, q = Fintype.card K * q := by simp
  have hh := sum_le_sum (s := univ) (fun j _ => hl j)
  refine ⟨le_antisymm he (hb.trans (hh.trans_eq hc)),fun j => ?_⟩
  by_contra hn
  have ht := sum_lt_sum (s := univ) (fun j _ => hl j)
    ⟨j,mem_univ _,lt_of_le_of_ne (hl j) hn⟩
  exact (hb.trans_lt ht).not_ge (hc.le.trans he)

theorem part_iff [Fintype L] [Nonempty L]
    (he : Fintype.card K * Fintype.card L ≤ Fintype.card Y) :
    (∃ (f : Y → L) (d : Y), Complete f F d) ↔ ¬ Parts F (Fintype.card L) := by
  refine ⟨fun ⟨f,d,h⟩ hp => hp.obstruct f d h,fun hn => ?_⟩
  obtain ⟨d,h⟩ := (tight_or_parts F he).resolve_right hn
  obtain ⟨R,hr⟩ := h.reserve Fintype.card_pos d
  obtain ⟨f,hf⟩ := hr.extend
  exact ⟨f,d,fun j hj => hf j (mem_incident.mpr hj)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
