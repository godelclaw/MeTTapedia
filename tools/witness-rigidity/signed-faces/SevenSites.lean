import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

/-!
# A counting obstruction for seven-site signed faces

Only numerical information on the six-site projections enters the proof.
The enumeration supplying that information is separate. All counts below
include multiplicities, even when two words have the same projection.
-/

namespace SignedFaces

open Finset

abbrev Site := Fin 7
abbrev Letter := Fin 3
abbrev Word := Site → Letter

def bit (w : Word) (i : Site) : ℕ := if w i ≠ 0 then 1 else 0
def width (w : Word) : ℕ := ∑ i, bit w i
def away (w : Word) (i : Site) : ℕ := width w - bit w i

/-- Deleting a letter keeps each word avoiding that letter at the chosen site. -/
def length (S : Finset Word) (i : Site) (a : Letter) : ℕ :=
  ∑ w ∈ S, if w i ≠ a then 1 else 0

def projected (S : Finset Word) (i : Site) (a : Letter) (k : ℕ) : ℕ :=
  ∑ w ∈ S, if w i ≠ a ∧ away w i = k then 1 else 0

/-- Hypotheses on all deletions, with finer data only for minimum ones. -/
structure WidthProfile (S : Finset Word) (extra : Site → Prop) : Prop where
  lower : ∀ i a, 23 ≤ length S i a
  widths : ∀ i a, length S i a = 23 → ∀ w ∈ S, w i ≠ a → away w i ≤ 3 ∨ away w i = 6
  full : ∀ i a, length S i a = 23 → projected S i a 6 ≤ 16
  split : ∀ i a, length S i a = 23 → projected S i a 6 ≤ 12 →
    projected S i a 6 ≤ 8 ∧ projected S i a 3 ≤ 8
  constant : ∀ i, length S i 0 = 23 → extra i

abbrev Profile (S : Finset Word) := WidthProfile S fun i => 1 ≤ projected S i 0 0

variable {S : Finset Word}

theorem twice (S : Finset Word) (i : Site) :
    length S i 0 + length S i 1 + length S i 2 = 2 * S.card := by
  unfold length
  rw [← sum_add_distrib, ← sum_add_distrib, Nat.mul_comm]
  apply sum_const_nat
  intro w _
  generalize w i = a
  fin_cases a <;> decide

structure Tight (S : Finset Word) : Prop where
  lower : ∀ i a, 23 ≤ length S i a
  upper : ∀ i a, length S i a ≤ 24
  signs : ∀ i, length S i 1 = 23 ∨ length S i 2 = 23
  both : ∀ i, length S i 0 ≠ 23 → length S i 1 = 23 ∧ length S i 2 = 23
  covers : ∀ i (z : Letter), ∃ a, length S i a = 23 ∧ z ≠ a

theorem tight {extra : Site → Prop} (h : WidthProfile S extra) (small : S.card ≤ 35) : Tight S := by
  have aux (i : Site) :
      (length S i 0 = 23 ∧ length S i 1 = 23 ∧ length S i 2 ≤ 24) ∨
      (length S i 0 = 23 ∧ length S i 2 = 23 ∧ length S i 1 ≤ 24) ∨
      (length S i 1 = 23 ∧ length S i 2 = 23 ∧ length S i 0 ≤ 24) := by
    have := twice S i
    have l := h.lower i 0
    have r := h.lower i 1
    have t := h.lower i 2
    omega
  refine ⟨h.lower, ?_, ?_, ?_, ?_⟩
  · intro i a
    have := aux i
    fin_cases a
    · change length S i 0 ≤ 24
      omega
    · change length S i 1 ≤ 24
      omega
    · change length S i 2 ≤ 24
      omega
  · intro i
    have := aux i
    omega
  · intro i
    have := aux i
    omega
  · intro i z
    have pick (a b : Letter) (ha : length S i a = 23) (hb : length S i b = 23)
        (different : a ≠ b) : ∃ c, length S i c = 23 ∧ z ≠ c := by
      by_cases e : z = a
      · exact ⟨b, hb, e.symm ▸ different⟩
      · exact ⟨a, ha, e⟩
    rcases aux i with ⟨a,b,_⟩ | ⟨a,b,_⟩ | ⟨a,b,_⟩
    · exact pick 0 1 a b (by decide)
    · exact pick 0 2 a b (by decide)
    · exact pick 1 2 a b (by decide)

theorem sparse {extra : Site → Prop} (h : WidthProfile S extra) (t : Tight S) (w : Word) (hw : w ∈ S) :
    width w ≤ 3 ∨ width w = 7 := by
  have each (i : Site) : width w - bit w i ≤ 3 ∨ width w - bit w i = 6 := by
    obtain ⟨a, ha, nz⟩ := t.covers i (w i)
    exact h.widths i a ha w hw nz
  by_cases all : ∀ i, w i ≠ 0
  · right
    simp [width, bit, all]
  simp only [not_forall, not_not] at all
  obtain ⟨i, hi⟩ := all
  have e := each i
  simp [bit, hi] at e
  rcases e with l | l
  · exact Or.inl l
  have zero (j : Site) : bit w j = 0 := by
    have ej := each j
    rw [l] at ej
    by_cases b : w j = 0 <;> simp [bit, b] at ej ⊢
  have : width w = 0 := by simp [width, zero]
  omega

/-- A nonzero letter has at most twelve occurrences. A projected full word
must have come from a full word, so lies in the third letter class. -/
theorem sign_small {extra : Site → Prop} (h : WidthProfile S extra) (t : Tight S) (small : S.card ≤ 35)
    (i : Site) (a : Letter) (nz : a ≠ 0) (ha : length S i a = 23) :
    projected S i a 6 ≤ 8 ∧ projected S i a 3 ≤ 8 := by
  apply h.split i a ha
  obtain ⟨b, bz, ba⟩ : ∃ b : Letter, b ≠ 0 ∧ b ≠ a := by
    by_cases e : (1 : Letter) = a
    · exact ⟨2, by decide, by rw [← e]; decide⟩
    · exact ⟨1, by decide, e⟩
  have cap : projected S i a 6 + length S i b ≤ S.card := by
    unfold projected length
    rw [← sum_add_distrib]
    apply le_trans _ (show (∑ _w ∈ S, (1:ℕ)) ≤ S.card by simp)
    apply sum_le_sum
    intro w hw
    by_cases e : w i ≠ a ∧ away w i = 6
    · have width7 : width w = 7 := by
        have := sparse h t w hw
        unfold away at e
        omega
      have n : w i ≠ 0 := by
        intro z
        simp [away, width7, bit, z] at e
      have same : w i = b := by
        have unique : ∀ a b z : Letter, a ≠ 0 → b ≠ 0 → b ≠ a → z ≠ 0 → z ≠ a → z = b :=
          by decide
        exact unique a b (w i) nz bz ba n e.1
      rw [ite_eq_left e, ite_eq_right (not_not.mpr same)]
    · rw [ite_eq_right e]
      split <;> decide
  have := t.lower i b
  omega

def number (S : Finset Word) (k : ℕ) : ℕ :=
  ∑ w ∈ S, if width w = k then 1 else 0

/-- At each site, at most eight triples avoid the site. -/
theorem triples {extra : Site → Prop} (h : WidthProfile S extra) (t : Tight S) (small : S.card ≤ 35) :
    number S 3 ≤ 14 := by
  let f (w : Word) (i : Site) : ℕ := if width w = 3 ∧ w i = 0 then 1 else 0
  have col (i : Site) : ∑ w ∈ S, f w i ≤ 8 := by
    obtain ⟨a, nz, ha⟩ : ∃ a : Letter, a ≠ 0 ∧ length S i a = 23 := by
      rcases t.signs i with e | e
      · exact ⟨1, by decide, e⟩
      · exact ⟨2, by decide, e⟩
    apply le_trans _ (sign_small h t small i a nz ha).2
    unfold projected
    apply sum_le_sum
    intro w _
    unfold f
    split
    · rename_i e
      simp [away, e.1, e.2, bit, Ne.symm nz]
    · exact Nat.zero_le _
  have row (w : Word) : ∑ i, f w i = 4 * (if width w = 3 then 1 else 0) := by
    by_cases e : width w = 3
    · have a : ∑ i, (f w i + bit w i) = 7 := by
        apply Eq.trans (sum_const_nat (m := 1) ?_) (by simp)
        intro i _
        by_cases z : w i = 0 <;> simp [f, bit, e, z]
      rw [sum_add_distrib, show ∑ i, bit w i = 3 from e] at a
      rw [ite_eq_left e]
      omega
    · simp [f, e]
  have bound : 4 * number S 3 ≤ 7 * 8 := by
    unfold number
    rw [mul_sum]
    simp_rw [← row]
    rw [sum_comm]
    exact (sum_le_sum (s := univ) (fun i _ => col i)).trans (by simp)
  omega

theorem full_entry (i : Site) (w : Word) (e : width w = 7) : w i ≠ 0 ∧ away w i = 6 := by
  have cap : width w ≤ (if w i = 0 then 6 else 7) := by
    have aux : ∑ j : Site, (bit w j + if w j = 0 then 1 else 0) = 7 := by
      apply Eq.trans (sum_const_nat (m := 1) ?_) (by simp)
      intro j _
      by_cases z : w j = 0 <;> simp [bit, z]
    rw [sum_add_distrib] at aux
    have b := single_le_sum (f := fun j => if w j = 0 then 1 else 0)
      (fun _ _ => Nat.zero_le _) (mem_univ i)
    unfold width
    split <;> split at b <;> omega
  by_cases z : w i = 0
  · simp [e, z] at cap
  · simp [away, e, bit, z]

theorem full_projected (S : Finset Word) (i : Site) :
    number S 7 ≤ projected S i 0 6 := by
  unfold number projected
  apply sum_le_sum
  intro w _
  split
  · rename_i e
    rw [ite_eq_left (full_entry i w e)]
  · exact Nat.zero_le _

theorem full_words {extra : Site → Prop} (h : WidthProfile S extra) (t : Tight S) (small : S.card ≤ 35) :
    number S 7 ≤ 16 := by
  let i : Site := 0
  by_cases z : length S i 0 = 23
  · exact (full_projected S i).trans (h.full i 0 z)
  obtain ⟨a,b⟩ := t.both i z
  have one := (sign_small h t small i 1 (by decide) a).1
  have two := (sign_small h t small i 2 (by decide) b).1
  suffices number S 7 ≤ projected S i 1 6 + projected S i 2 6 by omega
  unfold number projected
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro w _
  split
  · rename_i e
    rw [(full_entry i w e).2]
    by_cases k : w i = 1
    · simp [k]
    · simp [k]
  · exact Nat.zero_le _

/-- Count a singleton word twice at its one nonzero site. -/
def charge (w : Word) (i : Site) : ℕ :=
  bit w i + if width w = 1 then bit w i else 0

theorem charge_lower (h : Profile S) (i : Site) :
    24 ≤ ∑ w ∈ S, charge w i := by
  have lower := h.lower i 0
  have bonus : projected S i 0 0 ≤
      ∑ w ∈ S, if width w = 1 then bit w i else 0 := by
    unfold projected
    apply sum_le_sum
    intro w _
    split
    · rename_i e
      have pos : 1 ≤ width w := calc
        1 = bit w i := by simp [bit, e.1]
        _ ≤ width w := single_le_sum (f := bit w) (fun _ _ => Nat.zero_le _) (mem_univ i)
      have rem := e.2
      simp [away, bit, e.1] at rem
      have eq : width w = 1 := by omega
      simp [eq, bit, e.1]
    · exact Nat.zero_le _
  unfold charge
  rw [sum_add_distrib]
  change 24 ≤ length S i 0 + _
  by_cases eq : length S i 0 = 23
  · have := h.constant i eq
    omega
  · omega

/-- The extra charge costs nothing on rows of width at most two. -/
theorem charge_upper {extra : Site → Prop} (h : WidthProfile S extra) (t : Tight S) :
    (∑ w ∈ S, ∑ i, charge w i) ≤ 2*S.card + number S 3 + 5*number S 7 := by
  have two : 2 * S.card = ∑ _w ∈ S, 2 := by simp [Nat.mul_comm]
  unfold number
  rw [two, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro w hw
  unfold charge
  rw [sum_add_distrib, sum_ite_irrel, sum_const_zero]
  have := sparse h t w hw
  change width w + (if width w = 1 then width w else 0) ≤ _
  split_ifs <;> omega

/-- No set of at most 35 words can meet the six-site projection requirements. -/
theorem seven_sites (h : Profile S) : 36 ≤ S.card := by
  by_contra small
  have le : S.card ≤ 35 := by omega
  have t := tight h le
  have f := full_words h t le
  have r := triples h t le
  have hi := charge_upper h t
  have lo : 168 ≤ ∑ i, ∑ w ∈ S, charge w i := by
    apply le_trans _ (sum_le_sum (s := univ) (fun i _ => charge_lower h i))
    simp
  rw [sum_comm] at lo
  omega

/-- The extra charge is needed only in the extremal full layer.
Without the bonus the lower bound is 161. A full layer of size at
most fifteen gives an upper bound of 159. -/
theorem seven_saturated (h : WidthProfile S (fun i =>
    projected S i 0 6 = 16 → 1 ≤ projected S i 0 0)) : 36 ≤ S.card := by
  by_contra! p
  have le : S.card ≤ 35 := by omega
  have t := tight h le
  have r := triples h t le
  have hi := charge_upper h t
  have lo : 161 ≤ ∑ i, ∑ w ∈ S, charge w i := by
    have q (i : Site) : 23 ≤ ∑ w ∈ S, charge w i := by
      unfold charge
      rw [sum_add_distrib]
      exact le_trans (h.lower i 0) (Nat.le_add_right _ _)
    apply le_trans _ (sum_le_sum (s := univ) (fun i _ => q i))
    simp
  rw [sum_comm] at lo
  have need : 16 ≤ number S 7 := by omega
  apply p.not_ge
  refine seven_sites ⟨h.lower,h.widths,h.full,h.split,fun i e => h.constant i e ?_⟩
  exact le_antisymm (h.full i 0 e) (need.trans (full_projected S i))

end SignedFaces

#print axioms SignedFaces.seven_sites
