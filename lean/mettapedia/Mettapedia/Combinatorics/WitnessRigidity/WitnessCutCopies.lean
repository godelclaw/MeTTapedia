import Mettapedia.Combinatorics.WitnessRigidity.ReplicationTrace
import Mettapedia.Combinatorics.WitnessRigidity.WitnessCutBoundary

/-!
# Bounding the shared boundary by the number of repeated variables
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WitnessCut
open Finset CrossRead ProbeProjection Isolation SkipLaw SkipEdge SkipTrace SkipSparse SkipLoad PrefixFormula PrefixFormula.Form ProbeProjection.Rows
open scoped Classical

noncomputable section

variable {I Y K : Type*} {U B Z : Finset I} {x z : Bits I} {a b : Scheme Y I}
variable {R : Bits I → Bits Y → Prop} {F : K → Finset (Bits Y)}
variable {r n : ℕ}

open Replication

def copies (a : Scheme Y I) (B : Finset I) := reused a.uses ∪ (scope a ∩ B)

theorem copy_split {c : Scheme Y I} (h : c.uses = a.uses ++ b.uses) :
    copies a (B ∪ scope b) ⊆ copies c B ∧ copies b (B ∪ scope a) ⊆ copies c B := by
  simp only [copies,scope,h,reused_append,List.toFinset_append]
  constructor <;> intro i hi <;> simp only [mem_union,mem_inter] at hi ⊢ <;> tauto

theorem copies_narrow (h : (copies a B).card ≤ r) : Narrow r a B := by
  induction a generalizing B with
  | atom i => exact ⟨(card_le_card subset_union_right).trans h,trivial⟩
  | bit c => exact ⟨(card_le_card subset_union_right).trans h,trivial⟩
  | neg a ih =>
    refine ⟨(card_le_card subset_union_right).trans h,ih ?_⟩
    simpa [copies] using h
  | meet a b ih ig =>
    obtain ⟨hl,hr⟩ := copy_split (B := B) (uses_meet a b)
    exact ⟨(card_le_card subset_union_right).trans h,
      ih ((card_le_card hl).trans h),ig ((card_le_card hr).trans h)⟩
  | join a b ih ig =>
    obtain ⟨hl,hr⟩ := copy_split (B := B) (uses_join a b)
    exact ⟨(card_le_card subset_union_right).trans h,
      ih ((card_le_card hl).trans h),ig ((card_le_card hr).trans h)⟩

theorem repeated_narrow (h : (reused a.uses).card ≤ r) : Narrow r a ∅ :=
  copies_narrow (by simpa [copies] using h)

theorem linear_narrow (h : a.uses.Nodup) : Narrow 0 a ∅ := by
  apply repeated_narrow
  have he : reused a.uses = ∅ := by
    ext i
    have := List.nodup_iff_count_le_one.mp h i
    simp only [mem_reused,notMem_empty,iff_false]
    omega
  simp [he]

end

end Mettapedia.Combinatorics.WitnessRigidity.WitnessCut
