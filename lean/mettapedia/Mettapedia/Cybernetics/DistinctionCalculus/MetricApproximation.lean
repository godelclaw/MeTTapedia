import Mettapedia.Cybernetics.DistinctionCalculus.GroupTransfer
import Mettapedia.Cybernetics.DistinctionCalculus.MetricClosure

/-!
# Optimal metric approximation of a group observer

Raise the pair distances by the allowed one-sided error, clip at one
and take the metric closure. The resulting single observer is sufficient
to decide the feasibility of the opposite error budget.
-/

namespace Mettapedia.Cybernetics.DistinctionCalculus.Tolerance

open Mettapedia.Combinatorics.WitnessRigidity.Contingent
open Finset
variable {V : Type*} [DecidableEq V] {g : Dissimilarity V}
  {t : Tolerance V} {b : ℕ} {d e : ℚ}

omit [DecidableEq V] in
theorem diameter_mono {a c : Tolerance V} (le : ∀ x y, a.distance x y ≤ c.distance x y)
    (s : Finset V) : a.diameter.birth s ≤ c.diameter.birth s := by
  apply (a.diameter_le _ _ (c.diameter.nonneg s)).mpr
  intro x hx y hy
  exact (le x y).trans ((c.diameter_le s _ (c.diameter.nonneg _) |>.mp le_rfl) _ hx _ hy)

theorem raised_distance (g : Dissimilarity V) (hd : 0 ≤ d) {x y : V} (ne : x ≠ y) :
    (ofGroups (g.raise hd)).distance x y = min 1 (g.edge x y + d) := by
  rw [ofGroups_distance]
  have two : ({x,y} : Finset V).card = 2 := card_eq_two.mpr ⟨x,y,ne,rfl⟩
  simp [Dissimilarity.edge,Dissimilarity.raise,two]

theorem raised_bounds (hb : 2 ≤ b) (hd : 0 ≤ d) (fit : g.Expands t.diameter b d) (x y : V) :
    t.distance x y ≤ (ofGroups (g.raise hd)).distance x y := by
  by_cases ne : x = y
  · simp [ne]
  rw [raised_distance _ _ ne]
  refine le_min (t.distance_bounded ..) ?_
  rw [← diameter_edge]
  exact fit {x,y} (card_le_two.trans hb)

theorem raised_metric (g : Dissimilarity V) (hd : 0 ≤ d) (metric : (ofGroups g).Metric) :
    (ofGroups (g.raise hd)).Metric := by
  intro x y z
  by_cases xy : x = y
  · simp [xy]
  by_cases yz : y = z
  · simp [yz]
  by_cases xz : x = z
  · rw [xz,distance_self]
    exact add_nonneg (distance_nonnegative ..) (distance_nonnegative ..)
  rw [raised_distance _ _ xy,raised_distance _ _ yz,raised_distance _ _ xz]
  have h := metric x y z
  simp only [ofGroups_distance] at h
  have hx : 0 ≤ g.edge x y := g.nonneg _
  have hy : 0 ≤ g.edge y z := g.nonneg _
  rcases le_total 1 (g.edge x y + d) with left | left <;>
    rcases le_total 1 (g.edge y z + d) with right | right
  · rw [min_eq_left left,min_eq_left right]
    exact (min_le_left ..).trans (by norm_num)
  · rw [min_eq_left left,min_eq_right right]
    exact (min_le_left ..).trans (by linarith)
  · rw [min_eq_right left,min_eq_left right]
    exact (min_le_left ..).trans (by linarith)
  · rw [min_eq_right left,min_eq_right right]
    exact (min_le_right ..).trans (by linarith)

variable [Fintype V]

noncomputable def candidate (g : Dissimilarity V) (hd : 0 ≤ d) :=
  (ofGroups (g.raise hd)).closure

theorem candidate_upper (g : Dissimilarity V) (b : ℕ) (hd : 0 ≤ d) :
    g.Expands (candidate g hd).diameter b d := by
  intro s size
  refine (diameter_mono (ofGroups (g.raise hd)).closure_le _).trans ?_
  rw [diameter_ofGroups]
  exact g.upper _ b hd s size

theorem candidate_greatest (hb : 2 ≤ b) (hd : 0 ≤ d) (metric : t.Metric)
    (fit : g.Expands t.diameter b d) (s : Finset V) :
    t.diameter.birth s ≤ (candidate g hd).diameter.birth s :=
  diameter_mono ((ofGroups (g.raise hd)).closure_greatest metric (raised_bounds hb hd fit)) _

theorem candidate_iff (hb : 2 ≤ b) (hd : 0 ≤ d) :
    (∃ t : Tolerance V, t.Metric ∧ g.Expands t.diameter b d ∧ t.diameter.Expands g b e) ↔
      (candidate g hd).diameter.Expands g b e := by
  constructor
  · rintro ⟨t,mt,upper,lower⟩ s size
    exact (lower _ size).trans (add_le_add_left (candidate_greatest hb hd mt upper s) e)
  · exact fun h => ⟨candidate g hd,closure_metric _,candidate_upper g b hd,h⟩

omit [Fintype V] in
/-- Metric coherence is free when the original pair observer already
satisfies the triangle inequality. -/
theorem metric_half_gap (metric : (ofGroups g).Metric) (hb : 2 ≤ b) (hd : 0 ≤ d) :
    (∃ a : Tolerance V, a.Metric ∧ g.Distorts a.diameter b d) ↔
      ∀ s : Finset V, s.card ≤ b → g.birth s - g.pairwise.birth s ≤ 2*d := by
  constructor
  · rintro ⟨a,_,ok⟩
    exact (approximation g b hd).mp ⟨a,ok⟩
  · intro h
    obtain ⟨a,up,lo⟩ := (approximation g b hd).mpr h
    refine ⟨ofGroups (g.raise hd),raised_metric g hd metric,?_,?_⟩
    · rw [diameter_ofGroups]
      exact g.upper _ b hd
    · intro s size
      exact (lo s size).trans (add_le_add_left (diameter_mono (raised_bounds hb hd up) s) d)

end Mettapedia.Cybernetics.DistinctionCalculus.Tolerance
