import Mettapedia.Cybernetics.DistinctionCalculus.ThreePoints

/-!
# Sharp cost of simultaneous approximation

An arbitrary tolerance fits all small groups to error r. The original
pairs admit metric repair to error m. For 0 ≤ r ≤ 1/2, the exact worst
possible error of a single metric satisfying both demands is

    max r (min (1/3) (m + 2*r/3)).

Three points suffice to witness optimality for every pair of budgets.
In particular the uniform loss factor 5/3 is sharp.
-/

namespace Mettapedia.Cybernetics.DistinctionCalculus.ThreePoints
open Mettapedia.Combinatorics.WitnessRigidity.Contingent
open Finset Tolerance

variable {b : ℕ} {r m d : ℚ}

theorem exact_joint (v : Data) (hd : 0 ≤ d) (big : 3 ≤ b) :
    (∃ t : Tolerance (Fin 3), t.Metric ∧ v.observer.Distorts t.diameter b d) ↔
      max ((v.h-v.p)/2) (v.h/3) ≤ d := by
  rw [max_le_iff]
  constructor
  · rintro ⟨t,mt,fit⟩
    refine ⟨(group_iff v hd big).mp ⟨t,fit⟩,?_⟩
    have mid (x : Fin 3) : t.distance x 1 ≤ d := by
      have le := fit.1 {x,1} (card_le_two.trans (show 2 ≤ b by omega))
      change t.diameter.edge x 1 ≤ v.observer.edge x 1 + d at le
      simpa using le
    have top := fit.2 univ (by simpa)
    rw [triple] at top
    have bound : t.diameter.birth univ ≤ 2*d := by
      apply (t.diameter_le _ _ (by linarith)).mpr
      intro x _ y _
      linarith [mt x 1 y,mid x,mid y,t.distance_symm 1 y]
    linarith
  · rintro ⟨lower,cap⟩
    have ge : 0 ≤ (v.h-v.p)/2 := by linarith [v.ordered]
    exact joint_add ge ((group_iff v ge big).mpr le_rfl) (line_metric v)
      (line_fit v le_rfl) lower (by linarith)

/-- A family parametrized by the two separate upper bounds. -/
def exampleAt (hr : 0 ≤ r) (rr : r ≤ 1/2) (hm : 0 ≤ m) : Data where
  p := min (3*m) (1-2*r)
  h := min (3*m) (1-2*r) + 2*r
  nonneg := le_min (by linarith) (by linarith)
  ordered := le_add_of_nonneg_right (by linarith)
  bounded := by linarith [min_le_right (3*m) (1-2*r)]

theorem tradeoff (hr : 0 ≤ r) (rr : r ≤ 1/2) (hm : 0 ≤ m) (hd : 0 ≤ d) (big : 3 ≤ b) :
    (∀ g : Dissimilarity (Fin 3), (∃ a : Tolerance (Fin 3), g.Distorts a.diameter b r) →
      (∃ t : Tolerance (Fin 3), t.Metric ∧ (ofGroups g).DistortsAtMost t id m) →
      ∃ u : Tolerance (Fin 3), u.Metric ∧ g.Distorts u.diameter b d) ↔
      max r (min (1/3) (m + 2*r/3)) ≤ d := by
  constructor
  · intro test
    let v := exampleAt hr rr hm
    have delta : (v.h-v.p)/2 = r := by simp only [v,exampleAt]; ring
    have rep : v.p/3 ≤ m := by
      simp only [v,exampleAt]
      linarith [min_le_left (3*m) (1-2*r)]
    have cap : v.h/3 = min (1/3) (m + 2*r/3) := by
      simp only [v,exampleAt]
      rcases le_total (3*m) (1-2*r) with left | right
      · rw [min_eq_left left,min_eq_right (by linarith : m+2*r/3 ≤ 1/3)]
        ring
      rw [min_eq_right right,min_eq_left (by linarith : 1/3 ≤ m+2*r/3)]
      ring
    rw [← cap,← delta]
    exact (exact_joint v hd big).mp
      (test _ ((group_iff v hr big).mpr delta.le) ((repair_iff v m).mpr rep))
  · rintro budget g group ⟨t,mt,fit⟩
    exact joint hr group mt fit budget

/-- Pair repair and arbitrary tolerance fitting each cost 1/5,
while a single metric fitting the group costs exactly 1/3. -/
theorem sharp_example (big : 3 ≤ b) :
    ∃ g : Dissimilarity (Fin 3), ∀ d : ℚ, 0 ≤ d →
      ((∃ a : Tolerance (Fin 3), g.Distorts a.diameter b d) ↔ 1/5 ≤ d) ∧
      ((∃ t : Tolerance (Fin 3), t.Metric ∧ (ofGroups g).DistortsAtMost t id d) ↔ 1/5 ≤ d) ∧
      ((∃ t : Tolerance (Fin 3), t.Metric ∧ g.Distorts t.diameter b d) ↔ 1/3 ≤ d) := by
  let v : Data := ⟨3/5,1,by norm_num,by norm_num,le_rfl⟩
  refine ⟨v.observer,fun d hd => ?_⟩
  rw [group_iff v hd big,repair_iff v,exact_joint v hd big]
  norm_num [v,max_def]

end Mettapedia.Cybernetics.DistinctionCalculus.ThreePoints
