import Mettapedia.Combinatorics.WitnessRigidity.PersistentProbePrune

/-!
# The two Hamming neighborhoods and the exact fixed-pool criterion
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PersistentProbe
open Finset
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {H G W : Finset (Finset I)} {C : Finset I → Finset I} {D N : ℕ}

variable {F : QueryTree I Bool Bool d}


def Positive (H : Finset (Finset I)) (t : ℕ) (X : Finset I) : Prop :=
  ∃ E ∈ H, (E \ X).card ≤ t

def Hits (H : Finset (Finset I)) (k : ℕ) (R : Finset I) :=
  ∀ E ∈ H, k ≤ (E ∩ R).card

def Separates (H : Finset (Finset I)) (t : ℕ) (R : Finset I) :=
  ∀ A B : Finset I, A.card ≤ t → Positive H t B → A ∩ R ≠ B ∩ R

theorem positive_iff :
    Positive H t X ↔
      ∃ Y : Finset I, (∃ E ∈ H, E ⊆ Y) ∧ (X \ Y).card + (Y \ X).card ≤ t := by
  constructor
  · rintro ⟨E,he,hc⟩
    refine ⟨X ∪ E,⟨E,he,subset_union_right⟩,?_⟩
    rw [sdiff_eq_empty_iff_subset.mpr subset_union_left,card_empty,zero_add]
    refine le_trans (card_le_card ?_) hc
    intro i hi
    simp only [mem_sdiff,mem_union] at *
    tauto
  rintro ⟨Y,⟨E,he,hs⟩,hc⟩
  have hh := card_le_card (sdiff_subset_sdiff hs (Subset.refl X))
  exact ⟨E,he,by omega⟩

theorem zeros_exclude (h : Hits H (t+1) Z) (hp : Positive H t B) : ¬ Disjoint Z B := by
  obtain ⟨E,he,hc⟩ := hp
  intro hd
  have hh : E ∩ Z ⊆ E \ B := fun i hi =>
    mem_sdiff.mpr ⟨(mem_inter.mp hi).1,disjoint_left.mp hd (mem_inter.mp hi).2⟩
  have := (h E he).trans (card_le_card hh)
  omega

theorem completes (A R : Finset I) :
    (¬ Hits H (t+1) (R \ A)) ↔ ∃ B, Positive H t B ∧ A ∩ R = B ∩ R := by
  constructor
  · intro hn
    unfold Hits at hn
    push Not at hn
    obtain ⟨E,he,hc⟩ := hn
    refine ⟨A ∪ (E \ R),⟨E,he,?_⟩,?_⟩
    · have he' : E \ (A ∪ (E \ R)) = E ∩ (R \ A) := by
        ext
        simp only [mem_sdiff,mem_union,mem_inter]
        tauto
      rw [he']
      omega
    ext
    simp only [mem_sdiff,mem_union,mem_inter]
    tauto
  rintro ⟨B,hb,he⟩ hh
  apply zeros_exclude hh hb
  refine disjoint_left.mpr fun i hi h => (mem_sdiff.mp hi).2 ?_
  exact (mem_inter.mp (he.symm ▸ mem_inter.mpr ⟨h,(mem_sdiff.mp hi).1⟩ : i ∈ A ∩ R)).1

theorem sufficient (h : Hits H (2*t+1) R) (ha : A.card ≤ t) :
    Hits H (t+1) (R \ A) := by
  intro E he
  have hh : E ∩ (R \ A) = (E ∩ R) \ A := by ext; simp [and_assoc]
  rw [hh]
  have := h E he
  have := card_le_card_sdiff_add_card (s := E ∩ R) (t := A)
  omega

theorem fixed_iff : Separates H t R ↔ Hits H (2*t+1) R := by
  constructor
  · intro h E he
    by_contra hn
    obtain ⟨A,ha,hc⟩ := exists_subset_card_eq (min_le_right t (E ∩ R).card)
    have hh : ¬ Hits H (t+1) (R \ A) := by
      intro hu
      have hh := hu E he
      rw [show E ∩ (R \ A) = (E ∩ R) \ A by ext; simp [and_assoc],
        card_sdiff_of_subset ha] at hh
      omega
    obtain ⟨B,hp,he⟩ := (completes _ _).mp hh
    exact h A B (by omega) hp he
  intro h A B ha hb he
  exact (completes A R).mpr ⟨B,hb,he⟩ (sufficient h ha)

end

end Mettapedia.Combinatorics.WitnessRigidity.PersistentProbe
