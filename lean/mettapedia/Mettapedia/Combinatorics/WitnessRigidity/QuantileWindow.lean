import Mettapedia.Combinatorics.WitnessRigidity.QuantileExistence

/-!
# Locating one atom simultaneously in every cumulative distribution
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Quantile
open Finset LatticePacking
open scoped Classical

variable {I Ω B M : Type*} {A : I → Type*}
variable [AddCommGroup M] [LinearOrder M] [IsOrderedAddMonoid M]

noncomputable section

variable [∀ i, LinearOrder (A i)]
variable {μ : ∀ i, A i → M} {m : M}
variable {t : Finset (∀ i, A i)} {w : (∀ i, A i) → M} {x : ∀ i, A i}

theorem Sorted.step (h : Sorted t w μ m) (hx : x ∈ t) :
    below t w x < cdf t w x := by
  rw [split_atom,atom,ite_eq_left hx]
  exact lt_add_of_pos_left _ (h.pos x hx)

theorem Sorted.range (h : Sorted t w μ m) (hx : x ∈ t) :
    0 < cdf t w x ∧ cdf t w x ≤ m := by
  have hn : 0 ≤ below t w x :=
    sum_nonneg (fun z hz => h.nn z (mem_filter.mp hz).1)
  exact ⟨hn.trans_lt (h.step hx),
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun z hz _ => h.nn z hz)).trans_eq
      h.total⟩

/-- At height r take the first atom whose cumulative mass reaches r.
The convention here assigns a jump its right endpoint. -/
def Window [Fintype B] [LinearOrder B] (p : B → M) (r : M) (a : B) :=
  (∑ b with b < a, p b) < r ∧ r ≤ ∑ b with b ≤ a, p b

theorem Sorted.window (h : Sorted t w μ m) (hx : x ∈ t) (i : I) [Fintype (A i)]
    {r : M} (hlo : below t w x < r) (hhi : r ≤ cdf t w x) :
    Window (μ i) r (x i) := by
  unfold Window
  rw [h.toRealizes.event i,h.toRealizes.event i]
  constructor
  · apply lt_of_le_of_lt _ hlo
    apply sum_le_sum_of_subset_of_nonneg
    · intro z hz
      obtain ⟨hz,hzi⟩ := mem_filter.mp hz
      have ne : ¬ x ≤ z := fun hle => hzi.not_ge (hle i)
      exact mem_filter.mpr ⟨hz,lt_of_le_not_ge ((h.chain z hz x hx).resolve_right ne) ne⟩
    · exact fun z hz _ => h.nn z (mem_filter.mp hz).1
  · apply hhi.trans
    apply sum_le_sum_of_subset_of_nonneg
    · intro z hz
      obtain ⟨hz,hzx⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨hz,hzx i⟩
    · exact fun z hz _ => h.nn z (mem_filter.mp hz).1

theorem Sorted.endpoint (h : Sorted t w μ m) (hx : x ∈ t) (i : I) [Fintype (A i)] :
    Window (μ i) (cdf t w x) (x i) := h.window hx i (h.step hx) le_rfl

theorem Window.mono [Fintype B] [LinearOrder B] {p : B → M}
    (hn : ∀ a, 0 ≤ p a) {r r' : M} {a a' : B}
    (ha : Window p r a) (ha' : Window p r' a') (hr : r ≤ r') : a ≤ a' := by
  by_contra h
  have hl := lt_of_not_ge h
  apply ha.1.not_ge
  refine (hr.trans ha'.2).trans (sum_le_sum_of_subset_of_nonneg ?_ (fun b _ _ => hn b))
  intro b hb
  exact mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt (mem_filter.mp hb).2 hl⟩

theorem Window.unique [Fintype B] [LinearOrder B] {p : B → M}
    (hn : ∀ a, 0 ≤ p a) {r : M} {a a' : B}
    (ha : Window p r a) (ha' : Window p r a') : a = a' :=
  le_antisymm (ha.mono hn ha' le_rfl) (ha'.mono hn ha le_rfl)

end

end Mettapedia.Combinatorics.WitnessRigidity.Quantile
