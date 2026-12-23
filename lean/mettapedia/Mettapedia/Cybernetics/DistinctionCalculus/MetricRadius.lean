import Mettapedia.Cybernetics.DistinctionCalculus.MetricPaths

/-!
# An exact numerical test for two-sided metric error

For each group take the best pair. For each pair test all possible
positive lengths below the number of vertices. For a fixed length l,
the threshold is the deficit from the shortest l-edge walk divided by
l+1. The extra unit counts the final downward allowance on the group.
-/

namespace Mettapedia.Cybernetics.DistinctionCalculus
open Mettapedia.Combinatorics.WitnessRigidity.Contingent
open Finset
variable {V : Type*} [DecidableEq V] [Fintype V] {g : Dissimilarity V}
  {x y : V} {n b : ℕ} {c d : ℚ}

namespace GroupWalk

/-- Index zero stands for one edge. Vertices may repeat. -/
noncomputable def cost (g : Dissimilarity V) : ℕ → V → V → ℚ
  | 0, x, y => g.edge x y
  | n+1, x, y => univ.inf' ⟨x,mem_univ _⟩ (fun z => g.edge x z + cost g n z y)

theorem attains (g : Dissimilarity V) (x y : V) (n : ℕ) :
    GroupWalk g x y (n+1) (cost g n x y) := by
  induction n generalizing x with
  | zero => rw [cost]; exact one ..
  | succ n ih =>
    rw [cost]
    obtain ⟨z,_,e⟩ := exists_mem_eq_inf' (s := univ) ⟨x,mem_univ _⟩
      (fun z => g.edge x z + cost g n z y)
    rw [e]
    exact .cons x (ih z)

theorem minimum (w : GroupWalk g x y (n+1) c) : cost g n x y ≤ c := by
  induction n generalizing x c with
  | zero =>
    cases w with
    | cons u tail =>
      cases tail
      simp [cost]
  | succ n ih =>
    cases w with
    | @cons z _ _ _ u tail =>
      rw [cost]
      exact inf'_le_of_le (fun w => g.edge x w + cost g n w y) (mem_univ z) (add_le_add_right (ih tail) _)

/-- The amount required by this group, this pair and this length. -/
noncomputable def deficit (g : Dissimilarity V) (s : Finset V) (x y : V) (n : ℕ) :=
  (g.birth s - cost g n x y) / ((n : ℚ) + 2)

theorem deficit_le {s : Finset V} :
    deficit g s x y n ≤ d ↔
      ∀ c, GroupWalk g x y (n+1) c → g.birth s ≤ c + ((n+1 : ℕ) : ℚ)*d + d := by
  rw [deficit,div_le_iff₀ (by positivity)]
  constructor
  · intro le c w
    push_cast
    linarith [minimum w]
  · intro all
    have le := all _ (attains g x y n)
    push_cast at le
    linarith

end GroupWalk
namespace Tolerance
open GroupWalk

theorem radius_iff (hb : 2 ≤ b) (hd : 0 ≤ d) :
    (∃ t : Tolerance V, t.Metric ∧ g.Distorts t.diameter b d) ↔
      ∀ s : Finset V, s.card ≤ b → 1 < s.card →
        ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧
          ∀ k, k+2 ≤ Fintype.card V → deficit g s x y k ≤ d := by
  unfold Dissimilarity.Distorts
  rw [paths_iff hb hd hd]
  refine forall_congr' fun s => forall_congr' fun _ => forall_congr' fun _ =>
    exists_congr fun x => and_congr_right fun _ => exists_congr fun y =>
      and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun k => ?_
  rw [deficit_le]
  exact ⟨fun all bound c => all c bound,fun all c bound => all bound c⟩

end Tolerance
end Mettapedia.Cybernetics.DistinctionCalculus
