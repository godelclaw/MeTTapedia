import Mettapedia.Cybernetics.DistinctionCalculus.MetricInterpolation

/-!
# Combining loss of group information and metric repair

Suppose arbitrary pair tolerances fit all groups to error r and a
metric repairs the original pair values to error m. A single metric
fits all groups to error max(r, min(1/3, m+2r/3)). In particular, if
the two separate errors are at most e, the joint error is at most 5e/3.
-/

namespace Mettapedia.Cybernetics.DistinctionCalculus.Tolerance
open Mettapedia.Combinatorics.WitnessRigidity.Contingent
open Finset
variable {V : Type*} [DecidableEq V] {g : Dissimilarity V}
  {t : Tolerance V} {r m d : ℚ} {b : ℕ}

theorem large_pair (hr : 0 ≤ r)
    (group : ∃ a : Tolerance V, g.Distorts a.diameter b r)
    {s : Finset V} (size : s.card ≤ b) (big : 1 < s.card) :
    ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ g.birth s ≤ g.edge x y + 2*r := by
  obtain ⟨x,hx,y,hy,ne,eq⟩ := Dissimilarity.Binary.edge_max g.binary_pairwise big
  rw [g.pairwise_edge] at eq
  exact ⟨x,hx,y,hy,ne,by linarith [(approximation g b hr).mp group s size]⟩

/-- A universal cap on the extra cost. Distinct vertices receive distances
between d and twice d, subject to clipping at one. -/
theorem joint_cap (hr : 0 ≤ r)
    (group : ∃ a : Tolerance V, g.Distorts a.diameter b r)
    (gr : r ≤ d) (cap : 1 ≤ 3*d) :
    ∃ a : Tolerance V, a.Metric ∧ g.Distorts a.diameter b d := by
  let z : Tolerance V := ofReport (fun _ => ())
  have mz : z.Metric := ofReport_metric _
  have flat (x y : V) : z.distance x y = 0 := by simp [z,distance,ofReport]
  refine interpolate_fit mz (hr.trans gr) (hr.trans gr) ?_ ?_
  · intro x y
    rw [flat]
    exact add_le_add_left (g.nonneg _) d
  intro s size big
  obtain ⟨x,hx,y,hy,ne,le⟩ := large_pair hr group size big
  exact ⟨x,hx,y,hy,ne,by linarith,by linarith [g.bounded s,flat x y]⟩

/-- The factor 2/3 comes from two margins along a detour and the
permitted downward error on the group. -/
theorem joint_add (hr : 0 ≤ r)
    (group : ∃ a : Tolerance V, g.Distorts a.diameter b r)
    (mt : t.Metric) (pair : (ofGroups g).DistortsAtMost t id m)
    (gr : r ≤ d) (combo : 3*m + 2*r ≤ 3*d) :
    ∃ a : Tolerance V, a.Metric ∧ g.Distorts a.diameter b d := by
  have fit (x y : V) : |t.distance x y - g.edge x y| ≤ m := by
    simpa using pair x y
  refine interpolate_fit mt (show 0 ≤ d-m by linarith) (hr.trans gr) ?_ ?_
  · intro x y
    linarith [(abs_le.mp (fit x y)).2]
  intro s size big
  obtain ⟨x,hx,y,hy,ne,le⟩ := large_pair hr group size big
  exact ⟨x,hx,y,hy,ne,by linarith,by linarith [(abs_le.mp (fit x y)).1]⟩

theorem joint (hr : 0 ≤ r)
    (group : ∃ a : Tolerance V, g.Distorts a.diameter b r)
    (mt : t.Metric) (pair : (ofGroups g).DistortsAtMost t id m)
    (budget : max r (min (1/3) (m + 2*r/3)) ≤ d) :
    ∃ a : Tolerance V, a.Metric ∧ g.Distorts a.diameter b d := by
  obtain ⟨gr,h⟩ := max_le_iff.mp budget
  rcases min_le_iff.mp h with cap | combo
  · exact joint_cap hr group gr (by linarith)
  exact joint_add hr group mt pair gr (by linarith)

theorem five_thirds (hr : 0 ≤ r)
    (group : ∃ a : Tolerance V, g.Distorts a.diameter b r)
    (mt : t.Metric) (pair : (ofGroups g).DistortsAtMost t id r) :
    ∃ a : Tolerance V, a.Metric ∧ g.Distorts a.diameter b (5*r/3) :=
  joint_add hr group mt pair (by linarith) (by linarith)

end Mettapedia.Cybernetics.DistinctionCalculus.Tolerance
