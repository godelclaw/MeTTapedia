import MettapediaFourColor.StraightBranchWideSource

/-!
# Separate the exact load reaching hexagons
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

namespace Wide
open Port.Height.Flood

def sixes (G : SimpleGraph W) [G.LocallyFinite] :=
  Finset.univ.filter fun p => G.degree p = 6

def atSix (G : SimpleGraph W) [G.LocallyFinite] (h : W) :=
  ∑ p ∈ G.neighborFinset h, supplement G p h

def exposure (G : SimpleGraph W) [G.LocallyFinite] :=
  ∑ h ∈ sixes G, atSix G h

def contacts (G : SimpleGraph W) [G.LocallyFinite] :=
  ∑ h ∈ sixes G, (atFives G h).card

def surplus (G : SimpleGraph W) [G.LocallyFinite] :=
  ∑ h ∈ LargeFaces G, (G.degree h - 10)

omit [Fintype W] in
theorem post_push (e : G.Adj h g) (nonzero : post G h g ≠ 0) : Push G h g := by
  by_contra no
  apply nonzero
  unfold post
  split
  · rename_i degrees
    apply Nat.eq_zero_of_le_zero
    apply Finset.sup_le
    intro n hn
    obtain ⟨x, y, hx, gx, hy, gy, ne, rfl⟩ := (Finset.mem_filter.mp hn).2
    dsimp only [id]
    unfold gift
    split
    · rename_i dx
      have l : ¬Bump G x h := by
        rintro ⟨z, xz, hz, dz⟩
        exact no ⟨degrees.1, degrees.2, e, x, y, z, hx, gx, hy, gy, ne, hz, xz, dx.1, dx.2, dz⟩
      have r : ¬Bump G y h := by
        rintro ⟨z, yz, hz, dz⟩
        exact no ⟨degrees.1, degrees.2, e, y, x, z, hy, gy, hx, gx, ne.symm, hz, yz, dx.2, dx.1, dz⟩
      simp [rate, l, r]
    exact le_rfl
  rfl

omit [Fintype W] in
theorem low (quiet : QuietWings G) (dh : G.degree h < 7) :
    total G h = atSix G h := by
  unfold total atSix
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro p e
  have recv : post G p h = 0 := by
    by_contra n
    exact (not_le_of_gt dh) (quiet.higher (post_push ((G.mem_neighborFinset _ _).mp e).symm n))
  have no : G.degree h ≠ 7 := by omega
  have out : post G h p = 0 := by simp [post, no]
  simp [receipt, net, bill, recv, no, out]

theorem contact_bound : exposure G ≤ 4 * contacts G := by
  rw [contacts, Finset.mul_sum]
  refine Finset.sum_le_sum fun h _ => ?_
  have eq : 4 * (atFives G h).card =
      ∑ p ∈ G.neighborFinset h, if G.degree p = 5 then 4 else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
    rfl
  rw [eq]
  apply Finset.sum_le_sum
  intro p _
  by_cases dp : G.degree p = 5
  · rw [ite_eq_left dp]
    unfold supplement
    split_ifs <;> decide
  simp [dp, supplement]

theorem balanced :
    ((∑ p ∈ Fives G, tender G p : ℕ) : ℤ) = ∑ h, total G h := by
  have f : ∑ p ∈ Fives G, tender G p = ∑ p, tender G p := by
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro p _ off
    have d : G.degree p ≠ 5 := by simpa [Fives] using off
    simp [tender, bill, supplement, d]
  have cancel := Hinge.flip G (fun p h => (post G p h : ℤ))
  rw [f]
  unfold tender total receipt net
  push_cast
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [Hinge.flip G (fun p h => (bill G p h : ℤ)), Hinge.flip G (fun p h => (supplement G p h : ℤ))]
  omega

include geo in
theorem counted (quiet : QuietWings G) :
    ((∑ p ∈ Fives G, tender G p : ℕ) : ℤ) =
    (∑ h ∈ LargeFaces G, total G h) + exposure G := by
  rw [balanced, exposure, Nat.cast_sum, LargeFaces, sixes,
    Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro h _
  by_cases dh : 7 ≤ G.degree h
  · simp [dh, show G.degree h ≠ 6 by omega]
  rw [low quiet (not_le.mp dh)]
  by_cases s : G.degree h = 6
  · simp [s]
  have := geo.minimum_degree h
  have d : G.degree h = 5 := by omega
  simp [d, atSix, supplement]

end Wide

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
