import Mettapedia.Combinatorics.WitnessRigidity.TriggerSwitch

/-!
# Two overlapping prohibitions attain the deficit bound
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger.Rigidity
open Finset
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {S T U E F : Finset I} {i j : I}
variable {x y : Pair I} {X Y : Finset (Pair I)} {a b : Option Bool}
variable {P Q : Finset I → Prop}

def leftTest (E F U : Finset I) := U ⊆ E ∪ F ∧ ¬ E ⊆ U
def rightTest (F U : Finset I) := ¬ F ⊆ U

omit [Fintype I] in
theorem test_support (hi : i ∈ E) (hj : i ∈ F) :
    Antitone (leftTest E F) ∧ Antitone (rightTest F) ∧
      Pivot (leftTest E F) i (E.erase i) ∧ Pivot (rightTest F) i (F.erase i) := by
  refine ⟨fun _ _ h hu => ⟨h.trans hu.1,fun hs => hu.2 (hs.trans h)⟩,
    fun _ _ h hu hs => hu (hs.trans h),⟨⟨(erase_subset _ _).trans subset_union_left,
      fun h => notMem_erase _ _ (h hi)⟩,?_⟩,fun h => notMem_erase _ _ (h hj),?_⟩
  · rw [insert_erase hi]
    exact fun h => h.2 (Subset.refl _)
  rw [insert_erase hj]
  exact fun h => h (Subset.refl _)

theorem identity (hi : i ∈ E) (hj : i ∈ F) (x : Pair I) :
    mark (leftTest E F (active x) ∧ rightTest F (passive x)) +
      mark (active x = E ∪ F) + mark (active x ⊆ E ∪ F ∧ F ⊆ passive x) =
    mark (leftTest E F (active x) ∧ rightTest F (active x)) +
      mark (active x ⊆ E ∪ F ∧ F ⊆ active x) := by
  have hn : E ⊆ active x → ¬ F ⊆ passive x := fun he hf =>
    mem_compl.mp (disjoint x (hf hj)) (he hi)
  have he : active x = E ∪ F ↔ active x ⊆ E ∪ F ∧ E ⊆ active x ∧ F ⊆ active x := by
    rw [← union_subset_iff,← Subset.antisymm_iff]
  simp only [he,mark,leftTest,rightTest]
  split_ifs <;> grind

theorem tight (hi : i ∈ E) (hj : i ∈ F) :
    tally univ (fun x => leftTest E F (active x) ∧ rightTest F (passive x)) +
      2^(Fintype.card I - (E ∪ F).card) =
      tally univ (fun x => leftTest E F (active x) ∧ rightTest F (active x)) := by
  have he := sum_congr (s₁ := univ) rfl fun x _ => identity hi hj x
  simp only [sum_add_distrib] at he
  rw [balanced (show F ⊆ E ∪ F from subset_union_right)] at he
  have hu : cube (univ : Finset I) = univ := by ext; simp [mem_cube]
  have hw : (∑ x : Pair I, mark (active x = E ∪ F)) =
      2^(Fintype.card I - (E ∪ F).card) := by
    rw [← fiber_card]
    have hh := as_sum univ (fun x : Pair I => active x = E ∪ F)
    rw [hu] at hh
    rw [← hh,tally,hu]
    congr 1
    ext x
    simp [fiber]
  rw [as_sum,as_sum,hu,← hw]
  exact Nat.add_right_cancel he

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger.Rigidity
