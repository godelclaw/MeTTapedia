import Mettapedia.Combinatorics.WitnessRigidity.SensorGradePair

/-!
# Sharp examples for every order and deadline

For a degree of incompatibility that only depends on the number of
participants, the loss from retaining groups of order k is explicit.
The same example can exhibit many different jumps as the deadline grows.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Contingent.Dissimilarity
open Finset
variable {I : Type*} {k b : ℕ}

structure Profile where
  value : ℕ → ℚ
  nonneg : ∀ i, 0 ≤ value i
  bounded : ∀ i, value i ≤ 1
  mono : Monotone value
  small : ∀ i, i ≤ 1 → value i = 0

def Profile.observer (p : Profile) (I : Type*) : Dissimilarity I where
  birth s := p.value s.card
  nonneg _ := p.nonneg _
  bounded _ := p.bounded _
  mono := fun _ _ sub => p.mono (card_le_card sub)
  small _ le := p.small _ le

theorem Profile.restricted (p : Profile) (hk : 2 ≤ k) (s : Finset I) :
    ((p.observer I).restrict (orderAtMost k)).birth s = p.value (min s.card k) := by
  obtain ⟨t,sub,size⟩ := exists_subset_card_eq (min_le_left s.card k)
  apply le_antisymm
  · apply sup'_le (parts_ne _ s) (p.observer I).birth
    intro u hu
    obtain ⟨us,ok⟩ := (mem_parts _).mp hu
    exact p.mono (le_min (card_le_card us)
      (ok.elim (fun le => le.trans (by omega)) id))
  · have good : t ∈ parts (orderAtMost k) s :=
      (mem_parts _).mpr ⟨sub,.inr (size.le.trans (min_le_right ..))⟩
    exact (congrArg p.value size).symm.le.trans ((p.observer I).included good)

theorem Profile.error (p : Profile) (hk : 2 ≤ k) (I : Type*) [Fintype I]
    (enough : b ≤ Fintype.card I) {d : ℚ} (hd : 0 ≤ d) :
    (∃ h : Dissimilarity I, h.Supported (orderAtMost k) ∧ (p.observer I).Distorts h b d) ↔
      p.value b - p.value (min b k) ≤ 2*d := by
  rw [half_gap (pairs_of_two_le hk) hd]
  constructor
  · intro test
    obtain ⟨s,_,e⟩ := exists_subset_card_eq (s := (univ : Finset I))
      (show b ≤ univ.card by simpa)
    have h := test s e.le
    rw [p.restricted hk] at h
    simpa only [observer,e] using h
  · intro gap s size
    rw [p.restricted hk]
    change p.value s.card - _ ≤ _
    rcases le_or_gt s.card k with le | lt
    · rw [min_eq_left le,sub_self]
      exact mul_nonneg (by decide) hd
    rw [min_eq_right lt.le]
    rw [min_eq_right (lt.le.trans size)] at gap
    linarith [p.mono size]

def jump (m : ℕ) (hm : 2 ≤ m) : Profile where
  value i := if i < m then 0 else 1
  nonneg i := by split <;> decide
  bounded i := by split <;> decide
  mono := by
    intro i j le
    dsimp only
    split_ifs <;> first | decide | omega
  small i le := by simp [show i < m by omega]

/-- Every pair can be at zero distance even though any pairwise
representation has worst-case error at least one half. -/
theorem jump_error {m : ℕ} (hm : 2 < m) (I : Type*) [Fintype I]
    (enough : m ≤ Fintype.card I) {d : ℚ} (hd : 0 ≤ d) :
    (∃ h : Dissimilarity I, h.Binary ∧ ((jump m hm.le).observer I).Distorts h m d) ↔
      1 / 2 ≤ d := by
  unfold Binary
  rw [Profile.error _ le_rfl _ enough hd,min_eq_right hm.le]
  simp only [jump,lt_irrefl,hm,↓reduceIte]
  constructor <;> intro <;> linarith

end Mettapedia.Combinatorics.WitnessRigidity.Contingent.Dissimilarity
