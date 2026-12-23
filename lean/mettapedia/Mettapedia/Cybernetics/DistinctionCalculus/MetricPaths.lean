import Mettapedia.Cybernetics.DistinctionCalculus.GroupWalk

/-!
# The cost of imposing the triangle inequality

The distance between any two points in the greatest feasible metric is
the minimum of one and the shortest original walk with a fixed surcharge
on each step. A violating group therefore has one short certificate per
pair. The surcharge and the final downward error are independent.
-/

namespace Mettapedia.Cybernetics.DistinctionCalculus.Tolerance
open Mettapedia.Combinatorics.WitnessRigidity.Contingent
open Finset
variable {V : Type*} [DecidableEq V] {g : Dissimilarity V}
  {a : Tolerance V} {d e : ℚ} {b : ℕ}

def Realized (g : Dissimilarity V) (d : ℚ) (a : Tolerance V) :=
  ∀ x y, a.distance x y < 1 → ∃ n c, GroupWalk g x y n c ∧
    c + n*d = a.distance x y

theorem raised_realized (g : Dissimilarity V) (hd : 0 ≤ d) :
    Realized g d (ofGroups (g.raise hd)) := by
  intro x y lt
  by_cases ne : x = y
  · subst y
    exact ⟨_,_,.nil _,by simp⟩
  rw [raised_distance _ _ ne] at lt ⊢
  have cheap : g.edge x y + d < 1 := (min_lt_iff.mp lt).resolve_left (lt_irrefl _)
  exact ⟨_,_,GroupWalk.one _ _ _,by simp [min_eq_right cheap.le]⟩

theorem Realized.via (h : Realized g d a) (v : V) : Realized g d (a.via v) := by
  intro x y lt
  rw [via_distance] at lt ⊢
  rcases le_total (a.distance x y) (a.distance x v + a.distance v y) with l | l
  · rw [min_eq_left l] at lt ⊢
    exact h x y lt
  rw [min_eq_right l] at lt ⊢
  obtain ⟨n,c,p,first⟩ := h x v (by linarith [a.distance_nonnegative v y])
  obtain ⟨m,c',q,last⟩ := h v y (by linarith [a.distance_nonnegative x v])
  refine ⟨_,_,p.append q,?_⟩
  rw [Nat.cast_add,add_mul]
  linarith

theorem Realized.closeOn (h : Realized g d a) (l : List V) : Realized g d (a.closeOn l) := by
  induction l generalizing a with
  | nil => exact h
  | cons v l ih => exact ih (h.via v)

variable [Fintype V]

theorem candidate_path (hd : 0 ≤ d) {x y : V} {n : ℕ} {c : ℚ}
    (p : GroupWalk g x y n c) : (candidate g hd).distance x y ≤ c + n*d := by
  induction p with
  | nil => simp
  | @cons x y n c u w ih =>
    have step : (candidate g hd).distance u x ≤ g.edge u x + d := by
      by_cases ne : u = x
      · simp [ne,hd]
      apply le_trans ((ofGroups (g.raise hd)).closure_le _ _)
      rw [raised_distance _ _ ne]
      exact min_le_right _ _
    have tri : (candidate g hd).Metric := closure_metric _
    rw [Nat.cast_add,Nat.cast_one,add_mul]
    linarith [tri u x y]

theorem short_path (hd : 0 ≤ d) {x y : V} (ne : x ≠ y)
    (lt : (candidate g hd).distance x y < 1) :
    ∃ k c, k+2 ≤ Fintype.card V ∧ GroupWalk g x y (k+1) c ∧
      c + ((k+1 : ℕ) : ℚ)*d = (candidate g hd).distance x y := by
  have h : Realized g d (candidate g hd) := (raised_realized g hd).closeOn _
  obtain ⟨n,c,p,eq⟩ := h _ _ lt
  obtain ⟨k,w,q,size,len,le⟩ := p.shorten ne
  exact ⟨k,w,size,q,le_antisymm
    ((add_le_add le (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr len) hd)).trans eq.le)
      (candidate_path hd q)⟩

theorem paths_iff (hb : 2 ≤ b) (hd : 0 ≤ d) (he : 0 ≤ e) :
    (∃ t : Tolerance V, t.Metric ∧ g.Expands t.diameter b d ∧ t.diameter.Expands g b e) ↔
      ∀ s : Finset V, s.card ≤ b → 1 < s.card →
        ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧
          ∀ k c, k+2 ≤ Fintype.card V → GroupWalk g x y (k+1) c →
            g.birth s ≤ c + ((k+1 : ℕ) : ℚ)*d + e := by
  rw [candidate_iff hb hd]
  let a := candidate g hd
  constructor
  · intro fit s size big
    obtain ⟨x,hx,y,hy,ne,eq⟩ := Dissimilarity.Binary.edge_max a.binary_diameter big
    rw [diameter_edge] at eq
    refine ⟨x,hx,y,hy,ne,fun k c _ p => ?_⟩
    exact (fit s size).trans (add_le_add_left (eq.le.trans (candidate_path hd p)) e)
  · intro cover s size
    rcases le_or_gt s.card 1 with small | big
    · rw [g.small _ small]
      exact add_nonneg (a.diameter.nonneg _) he
    obtain ⟨x,hx,y,hy,ne,all⟩ := cover s size big
    have le : a.distance x y ≤ a.diameter.birth s :=
      (a.diameter_le _ _ (a.diameter.nonneg _) |>.mp le_rfl) _ hx _ hy
    refine le_trans ?_ (add_le_add_left le e)
    by_cases cheap : a.distance x y < 1
    · obtain ⟨k,c,bound,p,eq⟩ := short_path hd ne cheap
      exact (all _ _ bound p).trans (add_le_add_left eq.le e)
    exact (g.bounded s).trans ((le_of_not_gt cheap).trans (le_add_of_nonneg_right he))

end Mettapedia.Cybernetics.DistinctionCalculus.Tolerance
