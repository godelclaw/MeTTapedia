import Mettapedia.Combinatorics.WitnessRigidity.CirculationRoundingTransport

/-!
# Balanced visits from a single permutation

A moved slot represents one visit to a vertex. The permutation sends it
along an allowed edge. At most one slot per vertex can be partially full,
so equal masses have visit counts differing by at most one.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CirculationRounding
open Finset
open scoped Classical

variable {X Y : Type*} {m g : ℕ}

variable {M : X → ℚ} {f : X → X → ℚ} {σ : Equiv.Perm (Slot X g)}

def Active (σ : Equiv.Perm (Slot X g)) (u : Slot X g) := σ u ≠ u

theorem active_next (σ : Equiv.Perm (Slot X g)) (u : Slot X g) :
    Active σ (σ u) ↔ Active σ u := not_congr σ.injective.eq_iff

noncomputable def visits (σ : Equiv.Perm (Slot X g)) (x : X) :=
  univ.filter (fun i => Active σ (x,i))

structure Rounded (M : X → ℚ) (f : X → X → ℚ) (σ : Equiv.Perm (Slot X g)) : Prop where
  follows : ∀ u, Active σ u → 0 < f u.1 (σ u).1
  mandatory : ∀ x (i : Fin g), (i.val : ℚ) + 1 ≤ M x → Active σ (x,i)
  present : ∀ x (i : Fin g), Active σ (x,i) → (i.val : ℚ) < M x

theorem Flow.round [Fintype X] (h : Flow M g f) (loop : ∀ x, f x x = 0) :
    ∃ σ : Equiv.Perm (Slot X g), Rounded M f σ := by
  obtain ⟨σ, ok⟩ := h.permutation
  have move (u : Slot X g) (act : Active σ u) : 0 < between M f u (σ u) := by
    have := ok u
    simp only [transport, ite_eq_right (Ne.symm act), add_zero] at this
    exact this
  refine ⟨σ, ?_, ?_, ?_⟩
  · intro u act
    have nz := (move u act).ne'
    refine lt_of_le_of_ne (h.nonneg _ _) fun eq => nz ?_
    simp [between, ← eq]
  · intro x i must stay
    have pos := ok (x,i)
    rw [stay] at pos
    simp [transport, between, loop, full (i := i.val) must] at pos
  · intro x i act
    apply started
    refine lt_of_le_of_ne (portion_bounds _ _).1 fun eq => (move _ act).ne' ?_
    simp [between, share, ← eq]

theorem Rounded.all (h : Rounded M f σ) {x : X} (eq : M x = g) (i : Fin g) :
    Active σ (x,i) :=
  h.mandatory x i (by rw [eq, ← Nat.cast_succ]; exact Nat.cast_le.mpr i.isLt)

theorem Rounded.near (h : Rounded M f σ) {x y : X} (eq : M x = M y) :
    (visits σ x).card ≤ (visits σ y).card + 1 := by
  by_cases sub : visits σ x ⊆ visits σ y
  · exact (card_le_card sub).trans (Nat.le_succ _)
  obtain ⟨i, mem, out⟩ := Finset.not_subset.mp sub
  have cap : M y < (i.val : ℚ) + 1 := lt_of_not_ge
    fun le => out (mem_filter.mpr ⟨mem_univ _, h.mandatory _ _ le⟩)
  have incl : visits σ x ⊆ insert i (visits σ y) := by
    intro j hj
    by_cases same : j = i
    · exact mem_insert.mpr (.inl same)
    have lt := h.present x j (mem_filter.mp hj).2
    rw [eq] at lt
    have small : j.val < i.val + 1 := Nat.cast_lt (α := ℚ) |>.mp
      (by rw [Nat.cast_succ]; exact lt.trans cap)
    have hi := h.present x i (mem_filter.mp mem).2
    rw [eq] at hi
    have before : j.val + 1 ≤ i.val := by
      have := mt Fin.ext same
      omega
    exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, h.mandatory _ _
      (by rw [← Nat.cast_succ]; exact (Nat.cast_le.mpr before).trans hi.le)⟩)
  exact (card_le_card incl).trans (card_insert_le _ _)

theorem Rounded.floor_bound (h : Rounded M f σ) {x : X} {n : ℕ}
    (cap : M x ≤ g) (le : (n : ℚ) ≤ M x) : n ≤ (visits σ x).card := by
  have ng : n ≤ g := Nat.cast_le.mp (le.trans cap)
  let e : Fin n ↪ Fin g := Fin.castLEEmb ng
  have incl : univ.map e ⊆ visits σ x := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := mem_map.mp hi
    refine mem_filter.mpr ⟨mem_univ _, h.mandatory x _ ?_⟩
    change (j.val : ℚ) + 1 ≤ M x
    rw [← Nat.cast_succ]
    exact (Nat.cast_le.mpr j.isLt).trans le
  simpa using card_le_card incl

theorem Rounded.ceil_bound (h : Rounded M f σ) {x : X} {n : ℕ}
    (le : M x ≤ n) : (visits σ x).card ≤ n := by
  have incl : (visits σ x).image Fin.val ⊆ range n := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (Nat.cast_lt.mp ((h.present x j (mem_filter.mp hj).2).trans_le le))
  simpa [card_image_of_injective _ Fin.val_injective] using card_le_card incl

end Mettapedia.Combinatorics.WitnessRigidity.CirculationRounding
