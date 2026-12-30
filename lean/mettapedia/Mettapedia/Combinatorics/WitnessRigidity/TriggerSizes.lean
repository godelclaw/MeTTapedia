import Mettapedia.Combinatorics.WitnessRigidity.TriggerExtremal

/-!
# Bounding the number of distinct patterns of prescribed size
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger
open Finset CrossRead
open scoped Classical

noncomputable section

variable {I : Type} {S T : Finset I} {i j : I} {x y : Pair I}
variable {X : Finset (Pair I)} {b : Option Bool}

variable [Fintype I] {f : Pair I → Pair I}

def quota (t q : ℕ) (U : Finset (Finset I)) :=
  (U.filter fun T => T.card = t).card ≤ q

omit [Fintype I] in
theorem quota_mono (t q : ℕ) : Antitone (quota (I := I) t q) :=
  fun _ _ h hu => le_trans (card_le_card (filter_subset_filter _ h)) hu

omit [Fintype I] in
theorem quota_at (S : Finset I) (t q : ℕ) :
    quota t q S.powerset ↔ S.card.choose t ≤ q := by
  have he : S.powerset.filter (fun T => T.card = t) = S.powersetCard t := by
    ext T
    simp [mem_powersetCard]
  rw [quota,he,card_powersetCard]

theorem quota_volume (I : Type) [Fintype I] (t q : ℕ) :
    volume (quota (I := I) t q) =
      ∑ j ∈ (range (Fintype.card I + 1)).filter (fun j => j.choose t ≤ q),
        (Fintype.card I).choose j * 2^(Fintype.card I - j) := by
  have hh := sum_powerset_apply_card (x := (univ : Finset I))
    (fun j => if j.choose t ≤ q then 2^(Fintype.card I-j) else 0 : ℕ → ℕ)
  rw [powerset_univ,card_univ] at hh
  simp only [nsmul_eq_mul,Nat.cast_id,mul_ite,mul_zero] at hh
  simpa only [volume,quota_at,sum_filter] using hh

theorem distinct_patterns (I : Type) [Fintype I] (t q : ℕ) :
    IsGreatest {m : ℕ | ∃ Y : Finset (Pair I), Y.card = m ∧
      ∀ x ∈ Y, quota t q (profile Y x)}
      (∑ j ∈ (range (Fintype.card I + 1)).filter (fun j => j.choose t ≤ q),
        (Fintype.card I).choose j * 2^(Fintype.card I - j)) :=
  quota_volume I t q ▸ greatest (quota_mono t q)

theorem avoid_size (I : Type) [Fintype I] (t : ℕ) :
    IsGreatest {m : ℕ | ∃ Y : Finset (Pair I), Y.card = m ∧
      ∀ x ∈ Y, ∀ y ∈ Y, cross y x = ∅ → (cross x y).card ≠ t}
      (∑ j ∈ range t, (Fintype.card I).choose j * 2^(Fintype.card I - j)) := by
  have ht (S : Finset I) : (∀ T ⊆ S, T.card ≠ t) ↔ S.card < t := by
    refine ⟨fun h => ?_,fun h T he => ((card_le_card he).trans_lt h).ne⟩
    by_contra! hle
    obtain ⟨T,he,hc⟩ := exists_subset_card_eq hle
    exact h T he hc
  have he := forbidden (I := I) (fun T => T.card = t)
  simp only [ht] at he
  have hw : (∑ S ∈ (univ : Finset (Finset I)).filter (fun S => S.card < t),
      2^(Fintype.card I - S.card)) =
      ∑ j ∈ range t, (Fintype.card I).choose j * 2^(Fintype.card I - j) := by
    rw [← sum_fiberwise_of_maps_to (s := (univ : Finset (Finset I)).filter (fun S => S.card < t))
      (t := range t) (g := card)
      (fun _ hs => mem_range.mpr (mem_filter.mp hs).2)]
    refine sum_congr rfl fun j hj => ?_
    have heq : ((univ : Finset (Finset I)).filter (fun S => S.card < t)).filter
        (fun S => S.card = j) = univ.powersetCard j := by
      ext S
      simp only [mem_filter,mem_univ,true_and,mem_powersetCard,subset_univ]
      have := mem_range.mp hj
      omega
    rw [heq,sum_congr rfl (fun S h => congrArg (fun z => 2^(Fintype.card I - z) : ℕ → ℕ)
      (mem_powersetCard.mp h).2),sum_const,smul_eq_mul,card_powersetCard,card_univ]
  exact hw ▸ he

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger
