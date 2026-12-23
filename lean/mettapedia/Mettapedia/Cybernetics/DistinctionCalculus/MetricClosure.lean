import Mettapedia.Cybernetics.DistinctionCalculus.GroupObserver

/-!
# The greatest metric observer below given distances

A Floyd–Warshall pass repairs one intermediate point at a time.
Distances remain rational and bounded. The maximality proof implies
order independence and idempotence.
-/

namespace Mettapedia.Cybernetics.DistinctionCalculus.Tolerance

open Finset
variable {V : Type*} (a : Tolerance V)

def via (v : V) : Tolerance V where
  similarity x y := 1 - min (a.distance x y) (a.distance x v + a.distance v y)
  nonnegative x y := sub_nonneg.mpr ((min_le_left ..).trans (a.distance_bounded x y))
  bounded x y := sub_le_self _ (le_min (a.distance_nonnegative ..)
    (add_nonneg (a.distance_nonnegative ..) (a.distance_nonnegative ..)))
  reflexive x := by
    rw [distance_self,min_eq_left (add_nonneg (a.distance_nonnegative ..)
      (a.distance_nonnegative ..)),sub_zero]
  symmetric x y := by
    rw [a.distance_symm x y,a.distance_symm x v,a.distance_symm v y,add_comm]

theorem via_distance (v x y : V) :
    (a.via v).distance x y = min (a.distance x y) (a.distance x v + a.distance v y) := by
  simp [via,distance]

def TriangleAt (v : V) := ∀ x y, a.distance x y ≤ a.distance x v + a.distance v y

theorem via_triangle (v : V) : (a.via v).TriangleAt v := by
  intro x y
  simp only [via_distance,distance_self,add_zero,zero_add,min_self]
  exact min_le_right _ _

theorem via_preserves (v z : V) (old : a.TriangleAt z) : (a.via v).TriangleAt z := by
  intro x y
  simp only [via_distance]
  have direct := min_le_left (a.distance x y) (a.distance x v + a.distance v y)
  have bypass := min_le_right (a.distance x y) (a.distance x v + a.distance v y)
  rcases le_total (a.distance x z) (a.distance x v + a.distance v z) with l | l <;>
    rcases le_total (a.distance z y) (a.distance z v + a.distance v y) with r | r
  · rw [min_eq_left l,min_eq_left r]
    exact direct.trans (old x y)
  · rw [min_eq_left l,min_eq_right r]
    linarith [old x v]
  · rw [min_eq_right l,min_eq_left r]
    linarith [old v y]
  · rw [min_eq_right l,min_eq_right r]
    linarith [a.distance_nonnegative v z,a.distance_nonnegative z v]

def closeOn (l : List V) := l.foldl via a

theorem closeOn_le (l : List V) (x y : V) : (a.closeOn l).distance x y ≤ a.distance x y := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons v l ih =>
    exact (ih (a.via v)).trans ((a.via_distance v x y).le.trans (min_le_left ..))

theorem closeOn_greatest (l : List V) {t : Tolerance V} (mt : t.Metric)
    (le : ∀ x y, t.distance x y ≤ a.distance x y) (x y : V) :
    t.distance x y ≤ (a.closeOn l).distance x y := by
  induction l generalizing a with
  | nil => exact le x y
  | cons v l ih =>
    refine ih (a.via v) (fun u w => ?_)
    rw [via_distance]
    exact le_min (le u w) ((mt u v w).trans (add_le_add (le u v) (le v w)))

theorem closeOn_triangle (l : List V) (v : V) (h : v ∈ l ∨ a.TriangleAt v) :
    (a.closeOn l).TriangleAt v := by
  induction l generalizing a with
  | nil => exact h.resolve_left (by simp)
  | cons z l ih =>
    apply ih (a.via z)
    rcases h with mem | old
    · rcases List.mem_cons.mp mem with rfl | inside
      · exact .inr (a.via_triangle _)
      exact .inl inside
    exact .inr (a.via_preserves _ _ old)

variable [Fintype V]

noncomputable def closure := a.closeOn univ.toList

theorem closure_metric : a.closure.Metric :=
  fun _ v _ => a.closeOn_triangle univ.toList v (.inl (by simp)) _ _

theorem closure_le (x y : V) : a.closure.distance x y ≤ a.distance x y :=
  a.closeOn_le _ _ _

theorem closure_greatest {t : Tolerance V} (mt : t.Metric)
    (le : ∀ x y, t.distance x y ≤ a.distance x y) (x y : V) :
    t.distance x y ≤ a.closure.distance x y :=
  a.closeOn_greatest _ mt le _ _

theorem closure_fixed (h : a.Metric) (x y : V) : a.closure.distance x y = a.distance x y :=
  le_antisymm (a.closure_le _ _) (a.closure_greatest h (fun _ _ => le_rfl) _ _)

end Mettapedia.Cybernetics.DistinctionCalculus.Tolerance
