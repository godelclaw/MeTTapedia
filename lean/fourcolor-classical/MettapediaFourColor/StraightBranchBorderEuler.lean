import MettapediaFourColor.StraightBranchBorderLoad

/-!
# A universal lower bound on six-contacts and marked incidences with larger faces
-/
namespace FourColor.Augment.Local.Straight.Surround.Hinge.Branch
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open Port.Wheel.Parallel Port.Dual Port.Dual.Moment Port.Wheel.Parallel.Junction
open Plate EndCount LeafPay
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

variable {W : Type} [Fintype W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {p a b c d h g x y z u v t q w e i j k l : W}

namespace Border
open Wide Port.Height.Flood

def risk (G : SimpleGraph W) [G.LocallyFinite] : ℤ :=
  6 * (Wide.contacts G : ℤ) + ∑ h ∈ LargeFaces G, cost G h

/-- Only marked incidences at degrees eight through fourteen count here. -/
def affected (G : SimpleGraph W) [G.LocallyFinite] (h : W) :=
  if G.degree h ∈ Finset.Icc 8 14 then marks G h else 0

def incidences (G : SimpleGraph W) [G.LocallyFinite] :=
  Wide.contacts G + ∑ h ∈ LargeFaces G, affected G h

omit [Fintype W] in
theorem marks_le : marks G h ≤ G.degree h :=
  (Finset.card_filter_le _ _).trans_eq (G.card_neighborFinset_eq_degree h)

omit [Fintype W] in
theorem local_bound (dh : 7 ≤ G.degree h) :
    cost G h ≤ 6 * (affected G h : ℤ) := by
  have := marks_le (G := G) (h := h)
  simp only [cost, penalty, affected, Finset.mem_Icc]
  split_ifs <;> omega

theorem upper : risk G ≤ 6 * (incidences G : ℤ) := by
  rw [incidences, risk, Nat.cast_add, Nat.cast_sum, mul_add, Finset.mul_sum]
  exact add_le_add_right (Finset.sum_le_sum fun _ m => local_bound (Finset.mem_filter.mp m).2) _

theorem paid_out :
    ((∑ p ∈ Fives G, extra G p : ℕ) : ℤ) = ∑ h, (drain G h : ℤ) := by
  have f : ∑ p ∈ Fives G, extra G p = ∑ p, extra G p := by
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro p _ off
    have d : G.degree p ≠ 5 := by simpa [Fives] using off
    simp [extra, grant, d]
  rw [f]
  unfold extra drain
  push_cast
  exact Hinge.flip G (fun p h => (grant G p h : ℤ))

include geo in
theorem two_kinds :
    ((∑ p ∈ Fives G, extra G p : ℕ) : ℤ) =
      (∑ h ∈ LargeFaces G, (drain G h : ℤ)) + (∑ h ∈ sixes G, (drain G h : ℤ)) := by
  rw [paid_out, LargeFaces, sixes, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro h _
  by_cases dh : 7 ≤ G.degree h
  · simp [dh, show G.degree h ≠ 6 by omega]
  by_cases s : G.degree h = 6
  · simp [s]
  have := geo.minimum_degree h
  have d : G.degree h = 5 := by omega
  simp [d, drain, grant]

theorem at_sixes : (Wide.exposure G : ℤ) + (∑ h ∈ sixes G, (drain G h : ℤ)) ≤
    6 * (Wide.contacts G : ℤ) := by
  rw [Wide.exposure, Wide.contacts, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro h _
  have x := Finset.sum_le_sum (s := G.neighborFinset h) fun p _ => capped (G := G) (p := p) (h := h)
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm] at x
  exact_mod_cast x

variable (ok : Clear R) (blocked : ¬SmallMove geo) (no : ¬Supplies R)
include geo ok blocked no

theorem forced : 120 ≤ risk G := by
  have dirs : (Directions G).card = ∑ h ∈ LargeFaces G, G.degree h := by
    rw [Directions, Finset.card_sigma]
    exact Finset.sum_congr rfl fun h _ => card_neighborFinset_eq_degree G h
  have bal := ok.still.guards.balance
  rw [dirs] at bal
  have eq : (LargeFaces G).filter (· ∈ reserved G) = reserved G := by
    ext p
    exact Finset.mem_filter.trans ⟨And.right, fun t => ⟨(Finset.mem_filter.mp t).1, t⟩⟩
  have high := Finset.sum_le_sum (s := LargeFaces G) fun h e =>
    limit (h := h) geo ok no (Finset.mem_filter.mp e).2
  simp only [Finset.sum_add_distrib] at high
  rw [← Finset.sum_filter, eq, Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum, ← Nat.cast_sum, ← Nat.cast_sum] at high
  have low := required geo ok blocked
  have inj := secured_bound geo ok
  have account := Wide.counted geo ok.still.quiet
  have second := two_kinds geo
  rw [← Nat.cast_sum] at second
  have bound := at_sixes (G := G)
  unfold risk
  omega

theorem twenty : 20 ≤ incidences G := by
  have := (forced geo ok blocked no).trans upper
  omega

end Border

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
