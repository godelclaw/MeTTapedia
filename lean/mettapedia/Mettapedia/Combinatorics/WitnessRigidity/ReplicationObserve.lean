import Mettapedia.Combinatorics.WitnessRigidity.ReplicationBudget

/-!
# The least information needed for future multiplicity thresholds
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Replication
open Finset CrossRead CrossMass SkipTrace SkipProgram ProbeProjection
open scoped Classical

noncomputable section

variable {I J K : Type*} {p : Wiring I J} {q : Wiring J K}
variable {h l : List I} {i : I} {j : J}

/-- Addresses with more than r occurrences in the history. -/
def above (r : ℕ) (l : List I) := l.toFinset.filter fun i => r < l.count i

theorem mem_above {r : ℕ} : i ∈ above r l ↔ r < l.count i := by
  simp only [above,mem_filter,List.mem_toFinset]
  exact ⟨And.right,fun h => ⟨List.count_pos_iff.mp (by omega),h⟩⟩

theorem above_snoc (r : ℕ) (l : List I) (i : I) :
    (above r l).card < (above r (l ++ [i])).card ↔ l.count i = r := by
  have he (j : I) : j ∈ above r (l ++ [i]) ↔
      j ∈ above r l ∨ (i = j ∧ l.count i = r) := by
    rw [mem_above,mem_above,List.count_append]
    by_cases h : i = j
    · subst j
      simp only [List.count_cons_self,List.count_nil,true_and]
      omega
    · simp [h]
  by_cases h : l.count i = r
  · have hh : above r (l ++ [i]) = insert i (above r l) := by
      ext j
      simp [he,h,or_comm,eq_comm]
    have hn : i ∉ above r l := by simp [mem_above,h]
    rw [hh,card_insert_of_notMem hn]
    omega
  · have hh : above r (l ++ [i]) = above r l := by
      ext j
      simp [he,h]
    rw [hh]
    omega

/-- A single address suffices to distinguish any two different capped counts. -/
theorem distinguish {r : ℕ}
    (hh : ∀ i : I, ∀ n ≤ r+1, (above r (h ++ List.replicate n i)).card =
      (above r (l ++ List.replicate n i)).card)
    (hi : h.count i ≤ r) : l.count i = h.count i := by
  let n := r - h.count i
  have hn : n ≤ r := Nat.sub_le _ _
  have hu := hh i n (by omega)
  have hv := hh i (n+1) (by omega)
  rw [List.replicate_succ',← List.append_assoc,← List.append_assoc] at hv
  have hc : (h ++ List.replicate n i).count i = r := by
    rw [List.count_append,List.count_replicate_self]
    omega
  have ht := (above_snoc _ _ i).mpr hc
  rw [hu,hv,above_snoc,List.count_append,List.count_replicate_self] at ht
  omega

theorem capped {r : ℕ} :
    (∀ i : I, ∀ n ≤ r+1, (above r (h ++ List.replicate n i)).card =
      (above r (l ++ List.replicate n i)).card) ↔
    ∀ i, min (r+1) (h.count i) = min (r+1) (l.count i) := by
  constructor
  · intro hh i
    have hu := distinguish (i := i) hh
    have hv := distinguish (i := i) (h := l) (l := h) (r := r)
      (fun j n hn => (hh j n hn).symm)
    omega
  · intro hh i n _
    apply congrArg Finset.card
    ext j
    rw [mem_above,mem_above,List.count_append,List.count_append]
    specialize hh j
    omega

/-- Two histories have identical threshold counts in all continuation
contexts exactly when their occurrence vectors agree after saturation. -/
theorem contexts (r : ℕ) (h l : List I) :
    (∀ w, (above r (h ++ w)).card = (above r (l ++ w)).card) ↔
    ∀ i, min (r+1) (h.count i) = min (r+1) (l.count i) := by
  constructor
  · exact fun hh => capped.mp (fun _ _ _ => hh _)
  · intro hh w
    apply congrArg Finset.card
    ext i
    rw [mem_above,mem_above,List.count_append,List.count_append]
    specialize hh i
    omega

theorem reuse_contexts (h l : List I) :
    (∀ w, (reused (h ++ w)).card = (reused (l ++ w)).card) ↔
      h.toFinset = l.toFinset ∧ reused h = reused l := by
  rw [show reused (I := I) = above 1 by rfl, contexts]
  simp only [Finset.ext_iff,mem_above,List.mem_toFinset,← List.count_pos_iff]
  constructor
  · intro hh
    constructor <;> intro i <;> specialize hh i <;> omega
  · rintro ⟨hl,hr⟩ i
    specialize hl i
    specialize hr i
    omega

end

end Mettapedia.Combinatorics.WitnessRigidity.Replication
