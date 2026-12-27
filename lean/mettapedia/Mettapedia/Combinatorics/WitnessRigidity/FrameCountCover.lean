import Mettapedia.Combinatorics.WitnessRigidity.FrameCountBinary

/-!
# Covers by simultaneous linear tests on independent tuples
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FrameCount
open Finset Submodule Module
open scoped Classical

variable {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [Fintype V] {k n : ℕ} {T : Type*} [Fintype T]

noncomputable section

def allFrames (K V : Type*) [Field K] [AddCommGroup V] [Module K V] [Fintype V] (k : ℕ) :
    Finset (Fin k → V) := univ.filter (fun x => LinearIndependent K x)

theorem frame_card (dim : finrank K V = n) (room : k ≤ n) :
    ((allFrames K V k).card : ℚ) = frames (Fintype.card K) n k := by
  subst n
  unfold allFrames frames
  rw [← Fintype.card_subtype,← Nat.card_eq_fintype_card,card_linearIndependent room,
    Nat.cast_prod,prod_range]
  refine prod_congr rfl fun i _ => ?_
  rw [Nat.cast_sub (Nat.pow_le_pow_right Fintype.card_pos (le_trans i.isLt.le room)),
    Nat.cast_pow,Nat.cast_pow]

def Covers (f : T → Fin k → V →ₗ[K] K) :=
  ∀ x : Fin k → V, LinearIndependent K x → ∃ t, ∀ i, f t i (x i) ≠ 0

theorem cover_bound {f : T → Fin k → V →ₗ[K] K}
    (h : Covers f) (dim : finrank K V = n) (room : k ≤ n) :
    frames (Fintype.card K) n k ≤ Fintype.card T * peak (Fintype.card K) n k := by
  have a : allFrames K V k ⊆ univ.biUnion (fun t => tested (f t)) := by
    intro x hx
    have e := (mem_filter.mp hx).2
    obtain ⟨t,g⟩ := h x e
    exact mem_biUnion.mpr ⟨t,mem_univ t,mem_tested.mpr ⟨e,g⟩⟩
  have b := (card_le_card a).trans card_biUnion_le
  calc
    _ = ((allFrames K V k).card : ℚ) := (frame_card dim room).symm
    _ ≤ ∑ t, count (f t) := by unfold count; exact_mod_cast b
    _ ≤ ∑ _t : T, peak (Fintype.card K) n k :=
      sum_le_sum fun t _ => (sharp (f t) dim room).1
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]

end

end Mettapedia.Combinatorics.WitnessRigidity.FrameCount
