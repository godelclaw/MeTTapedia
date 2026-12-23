import Mettapedia.Cybernetics.DistinctionCalculus.JointError

/-!
# Sharp joint errors on three points

Only the outer pair has positive distance p. The full triple has
dissimilarity h. These examples realize the joint tradeoff for every
admissible choice of upper bounds on the two separate errors.
-/

namespace Mettapedia.Cybernetics.DistinctionCalculus.ThreePoints
open Mettapedia.Combinatorics.WitnessRigidity.Contingent
open Finset Tolerance

structure Data where
  p : ℚ
  h : ℚ
  nonneg : 0 ≤ p
  ordered : p ≤ h
  bounded : h ≤ 1

variable (v : Data)

def Data.observer : Dissimilarity (Fin 3) where
  birth s := if 0 ∈ s ∧ 2 ∈ s then (if 1 ∈ s then v.h else v.p) else 0
  nonneg s := by split_ifs <;> first | exact le_rfl | exact v.nonneg | exact v.nonneg.trans v.ordered
  bounded s := by
    split_ifs <;> first | exact zero_le_one | exact v.bounded | exact v.ordered.trans v.bounded
  mono := by
    intro s t sub
    dsimp only
    have := v.nonneg
    have := v.ordered
    have forward : 0 ∈ s ∧ 2 ∈ s → 0 ∈ t ∧ 2 ∈ t := fun h => ⟨sub h.1,sub h.2⟩
    have mid : 1 ∈ s → 1 ∈ t := fun h => sub h
    split_ifs <;> first | linarith | tauto
  small s size := by
    have no : ¬ (0 ∈ s ∧ 2 ∈ s) :=
      fun h => (by decide : (0 : Fin 3) ≠ 2) (card_le_one.mp size _ h.1 _ h.2)
    simp [no]

@[simp] theorem outer : v.observer.edge 0 2 = v.p := by
  simp +decide [Dissimilarity.edge,Data.observer]

@[simp] theorem triple : v.observer.birth univ = v.h := by simp [Data.observer]

@[simp] theorem middle (x : Fin 3) : v.observer.edge x 1 = 0 := by
  fin_cases x <;> simp +decide [Dissimilarity.edge,Data.observer]

theorem largest_pair : v.observer.pairwise.birth univ = v.p := by
  apply le_antisymm
  · apply (Dissimilarity.binary_iff _).mp v.observer.binary_pairwise _ _ v.nonneg
    intro x _ y _
    rw [Dissimilarity.pairwise_edge]
    fin_cases x <;> fin_cases y <;> simp +decide [Dissimilarity.edge,Data.observer] <;> exact v.nonneg
  · have le := v.observer.pairwise.edge_le (mem_univ 0) (mem_univ 2)
    simpa [Dissimilarity.pairwise_edge] using le

theorem group_iff {d : ℚ} (hd : 0 ≤ d) {b : ℕ} (big : 3 ≤ b) :
    (∃ t : Tolerance (Fin 3), v.observer.Distorts t.diameter b d) ↔ (v.h-v.p)/2 ≤ d := by
  rw [approximation _ _ hd]
  constructor
  · intro test
    have gap := test univ (by simpa)
    rw [triple,largest_pair] at gap
    linarith
  · intro bound s _
    by_cases has : 0 ∈ s ∧ 2 ∈ s
    · have low := v.observer.pairwise.edge_le has.1 has.2
      rw [Dissimilarity.pairwise_edge,outer] at low
      have high := v.observer.mono (subset_univ s)
      rw [triple] at high
      linarith
    have z : v.observer.birth s = 0 := by simp [Data.observer,has]
    linarith [v.observer.pairwise.nonneg s]

/-- Distances along the line are p/3 and the endpoint distance is 2p/3. -/
def Data.line : Tolerance (Fin 3) where
  similarity x y := 1 - if x = y then 0 else
    if x = 1 ∨ y = 1 then v.p/3 else 2*v.p/3
  nonnegative x y := by split_ifs <;> linarith [v.ordered,v.bounded]
  bounded x y := by split_ifs <;> linarith [v.nonneg]
  reflexive x := by simp
  symmetric x y := by simp only [eq_comm (a := x) (b := y),or_comm (a := x = 1)]

theorem line_metric : v.line.Metric := by
  intro x y z
  fin_cases x <;> fin_cases y <;> fin_cases z <;>
    simp +decide [distance,Data.line] <;> linarith [v.nonneg]

theorem line_fit {d : ℚ} (le : v.p/3 ≤ d) :
    (ofGroups v.observer).DistortsAtMost v.line id d := by
  intro x y
  rw [ofGroups_distance,abs_le]
  fin_cases x <;> fin_cases y <;>
    simp +decide [Dissimilarity.edge,Data.observer,distance,Data.line] <;>
      first | linarith [v.nonneg] | constructor <;> linarith [v.nonneg]

theorem repair_iff (d : ℚ) :
    (∃ t : Tolerance (Fin 3), t.Metric ∧ (ofGroups v.observer).DistortsAtMost t id d) ↔
      v.p/3 ≤ d := by
  refine ⟨?_,fun le => ⟨_,line_metric v,line_fit v le⟩⟩
  rintro ⟨t,mt,fit⟩
  have ends := abs_le.mp (fit 0 2)
  have l := abs_le.mp (fit 0 1)
  have r := abs_le.mp (fit 2 1)
  simp only [id_eq,ofGroups_distance,outer,middle] at ends l r
  linarith [mt 0 1 2,t.distance_symm 1 2]

end Mettapedia.Cybernetics.DistinctionCalculus.ThreePoints
