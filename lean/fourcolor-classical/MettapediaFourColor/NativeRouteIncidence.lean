import MettapediaFourColor.NativeRouteCoverage
import MettapediaFourColor.HexagonalParityTransport

/-!
# Route endpoint sums are actual selected degrees

Every selected edge is counted exactly once. Summing its two endpoint
indicators therefore gives the degree in the selected forest, regardless
of which incident face was chosen for its corridor.
-/

namespace FourColor.NativeRouteEdges

open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation SphericalParityRoutes
open HexagonalParityTransport
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (rotation : Data G)
  (H : SimpleGraph V) (sub : H ≤ G)
  (routes : ∀ c : H.ConnectedComponent, Route G rotation H sub c)

omit [Fintype V] [DecidableRel G.Adj] in
theorem dart_indicator (d : G.Dart) (v : V) :
    indicator d.fst v + indicator d.snd v = if v ∈ d.edge then 1 else 0 := by
  have distinct := d.adj.ne
  by_cases first : d.fst = v
  · rw [first] at distinct
    simp [indicator, SimpleGraph.Dart.edge, Sym2.mem_iff, first, Ne.symm distinct]
  · by_cases second : d.snd = v
    · simp [indicator, SimpleGraph.Dart.edge, Sym2.mem_iff, first, second]
    · simp [indicator, SimpleGraph.Dart.edge, Sym2.mem_iff,
        first, second, Ne.symm first, Ne.symm second]

theorem endpoint_incidence (v : V) :
    (∑ i : Index G rotation H sub routes,
      (indicator (dart G rotation H sub routes i).fst v +
        indicator (dart G rotation H sub routes i).snd v)) = H.degree v := by
  simp_rw [dart_indicator]
  rw [← SimpleGraph.card_incidenceFinset_eq_degree,
    SimpleGraph.incidenceFinset_eq_filter, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [← edge_image G rotation H sub routes, Finset.sum_image]
  intro i _ j _ same
  exact edge_injective G rotation H sub routes same

variable (choice : H.ConnectedComponent → ℕ → Bool)

theorem face_endpoint_incidence (v : V) :
    (∑ i : Index G rotation H sub routes,
      (indicator (faceDart G rotation H sub routes choice i).fst v +
        indicator (faceDart G rotation H sub routes choice i).snd v)) = H.degree v := by
  rw [← endpoint_incidence G rotation H sub routes v]
  apply Finset.sum_congr rfl
  intro i _
  unfold faceDart
  split_ifs
  · exact Nat.add_comm _ _
  · rfl

theorem image_endpoint_incidence {W : Type*} [DecidableEq W]
    (f : V → W) (faithful : Function.Injective f) (v : V) :
    (∑ i : Index G rotation H sub routes,
      (indicator (f (faceDart G rotation H sub routes choice i).fst) (f v) +
        indicator (f (faceDart G rotation H sub routes choice i).snd) (f v))) = H.degree v := by
  simpa only [indicator, faithful.eq_iff] using
    face_endpoint_incidence G rotation H sub routes choice v

theorem image_endpoint_absent {W : Type*} [DecidableEq W]
    (f : V → W) (v : W) (absent : ∀ w, f w ≠ v) :
    (∑ i : Index G rotation H sub routes,
      (indicator (f (faceDart G rotation H sub routes choice i).fst) v +
        indicator (f (faceDart G rotation H sub routes choice i).snd) v)) = 0 := by
  simp [indicator, absent]

end
end FourColor.NativeRouteEdges
