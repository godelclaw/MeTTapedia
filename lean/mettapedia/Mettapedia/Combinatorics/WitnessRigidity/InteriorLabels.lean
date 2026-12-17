import Mettapedia.Combinatorics.WitnessRigidity.InteriorRank

/-!
# Restriction to a maximal occupied label

At a maximal label, requiring its positive bits already fixes the
whole label. Only those positive bits cost orders of cancellation.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace BoundaryRank

open Filtration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x T : Finset ι} {i j : ι} {b c : Bool}
  {m n r s t a : ℕ} {U V : Submodule F (Finset ι → F)}


omit [Fintype ι] [DecidableEq ι] in
noncomputable def keep (P : Finset ι → Prop) :
    (Finset ι → F) →ₗ[F] (Finset ι → F) := by
  classical
  exact
    { toFun := fun u x => if P x then u x else 0
      map_add' := fun u v => by ext x; by_cases e : P x <;> simp [e]
      map_smul' := fun c u => by ext x; by_cases e : P x <;> simp [e] }

omit [Fintype ι] [DecidableEq ι] in
theorem keep_eq {P : Finset ι → Prop} (d : P x) : keep P u x = u x := by
  simp [keep,d]

omit [Fintype ι] [DecidableEq ι] in
theorem keep_off {P : Finset ι → Prop} (d : ¬P x) : keep P u x = 0 := by
  simp [keep,d]

omit [Fintype ι] [DecidableEq ι] in
theorem keep_ne {P : Finset ι → Prop} : keep P u x ≠ 0 ↔ P x ∧ u x ≠ 0 := by
  by_cases a : P x
  · rw [keep_eq a]; simp [a]
  rw [keep_off a]; simp [a]

noncomputable abbrev sliceAt (Y y : Finset ι) := keep (fun x => x ∩ Y = y)
noncomputable abbrev outside (Y : Finset ι) := keep (fun x => x ∩ Y ≠ ∅)

theorem slice_weight (f : Finset ι → F) (Y y) : weight (sliceAt Y y f) = (cell f Y y).card := by
  unfold weight sliceAt
  congr 1
  ext x
  simp [keep_ne, and_comm]

theorem keep_order (o : Vanishes f n) (y : Finset ι) :
    Vanishes (keep (fun x => y ⊆ x) f) (n-y.card) := by
  induction y using Finset.induction_on with
  | empty => simpa [keep] using o
  | @insert i y hi ih =>
    have e : keep (fun x => insert i y ⊆ x) f = cut F i true (keep (fun x => y ⊆ x) f) := by
      ext x
      by_cases a : i ∈ x <;> simp [keep,insert_subset_iff,cut_apply,onSide,a]
    rw [e,card_insert_of_notMem hi,← Nat.sub_sub]
    exact order ih i true

theorem maximal_slice (o : Vanishes u n) (hy : y ⊆ Y)
    (maxi : ∀ x, u x ≠ 0 → (x ∩ Y).card ≤ y.card) :
    Vanishes (sliceAt Y y u) (n-y.card) := by
  convert keep_order o y using 1
  ext x
  by_cases a : u x = 0
  · simp [sliceAt,keep,a]
  have e : y ⊆ x ↔ x ∩ Y = y := by
    refine ⟨fun h => (eq_of_subset_of_card_le (subset_inter h hy) (maxi x a)).symm,
      fun h => h ▸ inter_subset_left⟩
  simp [sliceAt,keep,e]

end BoundaryRank
end Mettapedia.Combinatorics.WitnessRigidity
