import Mettapedia.Cybernetics.DistinctionCalculus.GroupTransfer

/-!
# Interpolating a metric and pair observations

If a metric plus a uniform positive margin fits below the pairwise
ceilings, distances can increase by twice the margin subject to those
ceilings. Every broken line through a third point already pays two
margins. No finiteness of the carrier is required.
-/

namespace Mettapedia.Cybernetics.DistinctionCalculus.Tolerance
open Mettapedia.Combinatorics.WitnessRigidity.Contingent
open Finset
variable {V : Type*} [DecidableEq V] {g : Dissimilarity V}
  {t : Tolerance V} {u d : ℚ} {b : ℕ}

def interpolate (g : Dissimilarity V) (t : Tolerance V) (hu : 0 ≤ u) (hd : 0 ≤ d) :
    Tolerance V where
  similarity x y := 1 - if x = y then 0 else
    min 1 (min (g.edge x y + d) (t.distance x y + 2*u))
  nonnegative x y := by
    apply sub_nonneg.mpr
    split
    · exact zero_le_one
    exact min_le_left _ _
  bounded x y := by
    apply sub_le_self
    split
    · exact le_rfl
    exact le_min zero_le_one <| le_min (add_nonneg (g.nonneg _) hd)
      (add_nonneg (t.distance_nonnegative ..) (by linarith))
  reflexive x := by simp
  symmetric x y := by simp only [eq_comm (a := x),g.edge_symm x y,t.distance_symm x y]

theorem interpolate_dist (g : Dissimilarity V) (t : Tolerance V) (hu : 0 ≤ u) (hd : 0 ≤ d)
    {x y : V} (ne : x ≠ y) :
    (interpolate g t hu hd).distance x y =
      min 1 (min (g.edge x y + d) (t.distance x y + 2*u)) := by
  simp [distance,interpolate,ne]

theorem interpolate_metric (mt : t.Metric) (hu : 0 ≤ u) (hd : 0 ≤ d)
    (margin : ∀ x y, t.distance x y + u ≤ g.edge x y + d) :
    (interpolate g t hu hd).Metric := by
  let a := interpolate g t hu hd
  have lower (x y : V) (ne : x ≠ y) (short : a.distance x y < 1) :
      t.distance x y + u ≤ a.distance x y := by
    unfold a at *
    rw [interpolate_dist _ _ _ _ ne] at short ⊢
    have low := (min_lt_iff.mp short).resolve_left (lt_irrefl _)
    rw [min_eq_right low.le]
    exact le_min (margin x y) (by linarith)
  intro x y z
  by_cases xy : x = y
  · simp [xy]
  by_cases yz : y = z
  · simp [yz]
  by_cases xz : x = z
  · rw [xz,distance_self]
    exact add_nonneg (distance_nonnegative ..) (distance_nonnegative ..)
  change a.distance x z ≤ a.distance x y + a.distance y z
  rcases lt_or_ge (a.distance x y) 1 with l | l
  · rcases lt_or_ge (a.distance y z) 1 with r | r
    · have high : a.distance x z ≤ t.distance x z + 2*u := by
        rw [show a = interpolate g t hu hd from rfl,interpolate_dist _ _ _ _ xz]
        exact (min_le_right ..).trans (min_le_right ..)
      linarith [mt x y z,lower x y xy l,lower y z yz r]
    linarith [a.distance_bounded x z,a.distance_nonnegative x y]
  linarith [a.distance_bounded x z,a.distance_nonnegative y z]

theorem interpolate_upper (g : Dissimilarity V) (t : Tolerance V) (hu : 0 ≤ u)
    (hd : 0 ≤ d) (b : ℕ) : g.Expands (interpolate g t hu hd).diameter b d := by
  intro s _
  apply (diameter_le _ _ _ (add_nonneg (g.nonneg s) hd)).mpr
  intro x hx y hy
  by_cases ne : x = y
  · rw [ne,distance_self]
    exact add_nonneg (g.nonneg s) hd
  rw [interpolate_dist _ _ _ _ ne]
  exact ((min_le_right ..).trans (min_le_left ..)).trans (add_le_add_left (g.edge_le hx hy) _)

/-- It suffices to check a single witness pair per required group. -/
theorem interpolate_fit (mt : t.Metric) (hu : 0 ≤ u) (hd : 0 ≤ d)
    (margin : ∀ x y, t.distance x y + u ≤ g.edge x y + d)
    (witness : ∀ s : Finset V, s.card ≤ b → 1 < s.card →
      ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ g.birth s ≤ g.edge x y + 2*d ∧
        g.birth s ≤ t.distance x y + 2*u + d) :
    ∃ a : Tolerance V, a.Metric ∧ g.Distorts a.diameter b d := by
  let a := interpolate g t hu hd
  refine ⟨a,interpolate_metric mt hu hd margin,interpolate_upper g t hu hd b,?_⟩
  intro s size
  rcases le_or_gt s.card 1 with small | big
  · rw [g.small _ small]
    exact add_nonneg (a.diameter.nonneg _) hd
  obtain ⟨x,hx,y,hy,ne,lo,hi⟩ := witness s size big
  have le : a.distance x y ≤ a.diameter.birth s :=
    ((a.diameter_le _ _ (a.diameter.nonneg s)).mp le_rfl) _ hx _ hy
  refine le_trans ?_ (add_le_add_left le d)
  rw [show a = interpolate g t hu hd from rfl,interpolate_dist _ _ _ _ ne,
    ← min_add_add_right,← min_add_add_right]
  exact le_min (by linarith [g.bounded s]) (le_min (by linarith) hi)

end Mettapedia.Cybernetics.DistinctionCalculus.Tolerance
