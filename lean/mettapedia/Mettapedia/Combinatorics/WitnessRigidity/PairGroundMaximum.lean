import Mettapedia.Combinatorics.WitnessRigidity.PairGroundConstruct

/-!
# Maximum ground-set size including singleton first entries
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PairGround
open Finset PersistentProbe
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}
variable {e : ℕ}

theorem Rows.complete_one (h : Rows G C 1 D) : G = (core G).powersetCard 1 := by
  apply Subset.antisymm
  · exact fun _ ha => mem_powersetCard.mpr ⟨in_core ha,h.size _ ha⟩
  intro A ha
  obtain ⟨hu,hc⟩ := mem_powersetCard.mp ha
  obtain ⟨i,rfl⟩ := card_eq_one.mp hc
  obtain ⟨B,hb,hi⟩ := mem_core.mp (hu (mem_singleton_self _))
  rwa [eq_of_subset_of_card_le (singleton_subset_iff.mpr hi) (by
    rw [card_singleton,h.size _ hb])]

theorem Rows.core_one_le (h : Rows G C 1 D) : (core G).card ≤ D := by
  have he := congrArg card h.complete_one
  rw [card_powersetCard,Nat.choose_one_right] at he
  simpa only [he,Nat.choose_one_right] using h.count

theorem one_envelope (hm : m ≤ D) :
    gain 1 D m + m ≤ peak 1 D + pivot 1 D := by
  let p := pivot 1 D
  have hp := pivot_le 1 D
  have hl : D ≤ 2*p ∧ 2*p ≤ D+1 := by unfold p pivot; rw [one_mul]; omega
  rw [peak,gain,gain,Nat.choose_one_right,Nat.choose_one_right]
  change m*(D-m)+m ≤ p*(D-p)+p
  have he : p ≤ D := hp
  zify [hm,he] at hl ⊢
  rcases le_or_gt m p with h|h
  · have hh : (m:ℤ) ≤ p := by exact_mod_cast h
    nlinarith
  have hh : (p:ℤ)+1 ≤ m := by exact_mod_cast h
  nlinarith

theorem Rows.one (h : Rows G C 1 D) :
    (span G C).card ≤ peak 1 D + pivot 1 D := by
  have := h.tail_identity (by decide) h.complete_one
  have := one_envelope h.core_one_le
  omega

def sizes (t D : ℕ) : Set ℕ :=
  {v | ∃ (I : Type) (G : Finset (Finset I)) (C : Finset I → Finset I),
    Rows G C t D ∧ (span G C).card = v}

theorem attain (ht : 0 < t) (hd : t ≤ D) : peak t D + pivot t D ∈ sizes t D := by
  have hp : t ≤ pivot t D := by rw [pivot_iff]; nlinarith
  obtain ⟨I,G,C,h,_,_,he⟩ := construct ht hp (pivot_le t D)
  exact ⟨I,G,C,h,he⟩

theorem maximum_one (hd : 1 ≤ D) : IsGreatest (sizes 1 D) (peak 1 D + pivot 1 D) := by
  refine ⟨attain (by decide) hd,?_⟩
  rintro _ ⟨_,_,_,h,rfl⟩
  exact h.one

theorem cutoff_large (ht : 2 ≤ t) (hd : cutoff t ≤ D) : 4*(t+1) ≤ D := by
  obtain ⟨_,hs⟩ := stable_exists ht (e := 0) (by simpa using hd)
  exact hs.le

theorem maximum (ht : 2 ≤ t) (hd : cutoff t ≤ D) :
    IsGreatest (sizes t D) (peak t D + pivot t D) := by
  refine ⟨attain (by omega) (by have := cutoff_large ht hd; omega),?_⟩
  rintro _ ⟨_,_,_,h,rfl⟩
  exact h.sharp ht hd

end

end Mettapedia.Combinatorics.WitnessRigidity.PairGround
