import Mettapedia.Combinatorics.WitnessRigidity.BoundaryOrthogonal
import Mettapedia.Combinatorics.WitnessRigidity.BoundaryConflict

/-!
# Strict affine stability for Boolean indicators from rank four onward

At each signed threshold starting with fifteen eighths, an indicator
saves at least one more affine parameter. The dimension is measured
over the ternary field. The bound is uniform in the ambient cube.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace BoundaryRank

open Filtration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x T : Finset ι} {i j : ι} {b c : Bool}
  {m n r s t a : ℕ} {U V : Submodule F (Finset ι → F)}


omit [Fintype ι] in
theorem indicator_cut (ind : Indicator f) (i : ι) (b : Bool) : Indicator (cut F i b f) := by
  intro x
  rw [cut_apply]
  split
  · exact ind x
  exact Or.inl rfl

omit [Fintype ι] in
theorem cut_twist (f : Finset ι → F) (i : ι) (b : Bool) :
    cut F i b (twist f) = twist (cut F i b f) := by
  ext x
  simp [cut_apply,twist,mul_ite]

theorem no_first (ind : Indicator f) (h : First (twist f) n r) : False := by
  have large := h.large_order h.big
  obtain ⟨g,p,k,a,s⟩ := h.recode (by omega) ind
  have eq := h.eq
  rw [weight_twist,a.weight_eq] at eq
  have low : 2^(n+1) < weight g := by
    have e := tariff_mono (show 3 ≤ r by have := h.big; omega)
    rw [tariff_small (by decide),← eq,charge_le] at e
    norm_cast at e
    have : 0 < 2^(n+1) := by positivity
    omega
  have high := h.light
  rw [weight_twist,a.weight_eq] at high
  exact high.not_ge (sparse_gap (a.order.mp h.lower) (by omega) s (a.checks (by decide)) low)

theorem no_equality (ind : Indicator f) (big : 4 ≤ r) : ¬Tight (twist f) m r := by
  induction m generalizing f with
  | zero =>
    intro h
    have := h.large_order big
    omega
  | succ n ih =>
    intro h
    refine no_first ind (n := n) (r := r) ⟨h,big,?_⟩
    intro i b
    rw [cut_twist]
    exact ih (indicator_cut ind i b)

theorem boundary_equation (h : 2 ≤ r) :
    charge m n = tariff r ↔ 2^r * n + 2 * 2^m = 2^r * (2 * 2^m) := by
  rw [charge_eq,tariff,price_eq h]
  have z : (2:ℚ)^r ≠ 0 := by positivity
  rw [← mul_right_inj' z]
  have e : (2:ℚ)^r * ((4*(1-2/2^r)+4)*2^m) = 8*2^r*2^m - 8*2^m := by
    field_simp
    ring
  rw [e]
  have v : (2:ℚ)^r * n + 2 * 2^m = 2^r * (2 * 2^m) ↔
      2^r * n + 2 * 2^m = 2^r * (2 * 2^m) := by norm_cast
  rw [← v]
  constructor <;> intro k <;> linarith

theorem strict (ind : Indicator f) (p : Pivot (twist f) Y)
    (big : 4 ≤ rank (twist f) Y) :
    let r := rank (twist f) Y
    2^r * (2 * 2^Y.card) < 2^r * weight f + 2 * 2^Y.card := by
  intro r
  have v := rank_weight p
  change 2^r * _ ≤ 2^r * _ + _ at v
  rw [weight_twist] at v
  apply lt_of_le_of_ne v
  intro e
  apply no_equality ind big (m := Y.card)
  refine ⟨p.lower,dimension p,?_⟩
  rw [weight_twist,boundary_equation (by omega)]
  exact e.symm

/-- At or below the signed threshold of rank r, at most r−1 additional
physical coordinates beyond the pivot suffice for Boolean indicators. -/
theorem improved (ind : Indicator f) (p : Pivot (twist f) Y) (big : 4 ≤ r)
    (w : 2^r * weight f + 2 * 2^Y.card ≤ 2^r * (2 * 2^Y.card)) :
    rank (twist f) Y < r := by
  have u : Below (weight (twist f)) Y.card r := by
    rw [Below,weight_twist]
    have : 0 < 2^Y.card := by positivity
    omega
  have v : rank (twist f) Y ≤ r := p.stability_rank u
  by_contra! h
  have := strict ind p (big.trans h)
  dsimp only at this
  rw [le_antisymm v h] at this
  exact w.not_gt this

theorem boolean_projection (ind : Indicator f) (deg : DegreeLE f n)
    (size : Fintype.card ι = n+m) (pos : 0 < weight f) (big : 4 ≤ r)
    (w : 2^r * weight f + 2 * 2^m ≤ 2^r * (2 * 2^m)) :
    ∃ S, S.card < m+r ∧ AffineProjection (twist f) S ∧ DegreeLE (projected (twist f) S) (r-1) := by
  have o : Vanishes (twist f) m := by simpa [size] using degree_iff.mp deg
  have lt : weight f < 2 * 2^m := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2^r)
    have : 0 < 2^m := by positivity
    omega
  obtain ⟨Y,p,t⟩ := pivot_exact o (by rwa [weight_twist]) (by rwa [weight_twist])
  subst m
  have h := improved ind p big w
  unfold rank at h
  obtain ⟨S,_,sz,q⟩ := project p
  exact ⟨S,by omega,q,((o.projected_cost S).mono (by omega)).degree⟩

end BoundaryRank
end Mettapedia.Combinatorics.WitnessRigidity
