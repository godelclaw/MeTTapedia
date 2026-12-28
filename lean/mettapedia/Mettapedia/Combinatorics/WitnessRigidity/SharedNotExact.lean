import Mettapedia.Combinatorics.WitnessRigidity.SharedNotExtension

/-!
# The phase budget is exact for actual binary gates on an arbitrary finite promise
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SharedNot
open Finset InversionBatches
open scoped Classical

variable {X J : Type*}

noncomputable section

variable {S T : Pool X} {p q : X → Bool} {out : X → J → Bool} {k : ℕ}
variable [Fintype X] [Fintype J]

attribute [-instance] Fintype.decidablePiFintype in
theorem monotone_outputs (h : Respects (Seen S) out) : Computes out S k := by
  suffices ∀ U : Finset J, ∀ T : Pool X, S ⊆ T →
      (∀ j ∉ U, (fun x => out x j) ∈ T) → Computes out T k from
    this univ S (Subset.refl _) (by simp)
  intro U
  induction U using Finset.induction_on with
  | empty => exact fun _ _ ht => .finish fun j => ht j (notMem_empty _)
  | @insert j U _ ih =>
    intro T hs ht
    have hj : Respects (Seen S) (fun x => out x j) := fun _ _ hxy => h hxy j
    apply realize hj hs
    apply ih _ (hs.trans (subset_insert _ _))
    intro i hi
    by_cases he : i = j
    · subst i; exact mem_insert_self _ _
    · exact mem_insert_of_mem (ht i (by simp [he,hi]))

attribute [-instance] Fintype.decidablePiFintype in
theorem complete (h : Gates k (Seen S) out) : Computes out S k := by
  induction k generalizing S with
  | zero =>
    rw [Gates] at h
    exact monotone_outputs h
  | succ k ih =>
    rw [Gates] at h
    obtain ⟨p,hp,hg⟩ := h
    apply realize hp (Subset.refl S)
    apply Computes.neg (mem_insert_self p S)
    apply ih
    rw [seen_bit,seen_add hp]
    exact hg

theorem computes_iff : Computes out S k ↔ Phases (Seen S) out (2^k) :=
  ⟨fun h => h.sound.phases,fun h => complete h.gates⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.SharedNot
