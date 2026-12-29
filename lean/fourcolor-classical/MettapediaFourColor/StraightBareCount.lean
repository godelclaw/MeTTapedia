import MettapediaFourColor.StraightBareWindow
import MettapediaFourColor.StraightPoleTallSlots

/-!
# Pentagons, hexagons and incidences with large vertices

Every pentagon with no large neighbour needs at least 15/2 incidences
between hexagons and large vertices on average. Repeated incidences with
the same pentagon and both directions of large-large edges cost extra.
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Dual.Moment Port.Wheel.Parallel ExceptionalCoreCollision
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  [Fintype W] (geo : WheelGeometricDomain.Data R) (h : StripRules R)

namespace BareRim

theorem across (G : SimpleGraph W) [G.LocallyFinite] (f : W → ℕ) :
    (∑ a ∈ LargeFaces G, ∑ z ∈ G.neighborFinset a, f z) =
      ∑ z, largeDegree G z * f z := by
  have nbr (a : W) : G.neighborFinset a = Finset.univ.filter (G.Adj a) := by
    ext; simp
  simp_rw [nbr, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  have eq : (LargeFaces G).filter (fun a => G.Adj a z) =
      (G.neighborFinset z).filter (fun a => 7 ≤ G.degree a) := by
    ext
    simp [LargeFaces, and_comm, adj_comm]
  rw [← Finset.sum_filter, eq, Finset.sum_const, smul_eq_mul]
  rfl

theorem five_marks (G : SimpleGraph W) [G.LocallyFinite] :
    (∑ z, 2 * (nearBare G z).card) = 10 * (holes G).card := by
  have tally := required_total (G := G)
  have both : Finset.univ.filter (fun z => G.degree z = 5 ∧ Touch G z) =
      (Fives G).filter (Touch G) := by simp [Fives, Finset.filter_filter]
  unfold required at tally
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, both, Finset.sum_const, smul_eq_mul] at tally
  have part := Finset.card_filter_add_card_filter_not (s := Fives G) (p := Touch G)
  unfold holes
  omega

include h in
theorem pay_enough (z : W) : 2 * (nearBare G z).card ≤ largeDegree G z * pay G z := by
  by_cases m : (nearBare G z).Nonempty
  · have one : (nearBare G z).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro p hp q hq
      obtain ⟨bp, zp⟩ := near_iff.mp hp
      obtain ⟨bq, zq⟩ := near_iff.mp hq
      by_contra ne
      exact h.alone ⟨bp, bq, ne, z, zp.symm, zq.symm⟩
    obtain ⟨p, hp⟩ := m
    obtain ⟨bp, zp⟩ := near_iff.mp hp
    obtain ⟨a, za, ha⟩ := sees h.cov bp.1 bp.2 zp.symm
    have low : 0 < largeDegree G z := large_iff.mpr ⟨a, za, ha.1⟩
    unfold pay
    rw [ite_eq_left (show (nearBare G z).Nonempty from ⟨p, hp⟩)]
    split
    · next j => have := joint_iff.mpr j; omega
    omega
  rw [Finset.not_nonempty_iff_eq_empty.mp m, Finset.card_empty, mul_zero]
  exact Nat.zero_le _

include geo h in
theorem demand : 15 * (holes G).card ≤ 2 * hexEdges G := by
  have payed := Finset.sum_le_sum (s := Finset.univ) fun z _ => pay_enough h z
  rw [five_marks, ← across] at payed
  have cap := Finset.sum_le_sum (s := LargeFaces G) fun a m =>
    rim_pay geo h (a := a) (Finset.mem_filter.mp m).2
  have count (a : W) : (∑ z ∈ G.neighborFinset a, six G z) = (hexRim G a).card := by
    unfold six hexRim
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  rw [← Finset.mul_sum, ← Finset.mul_sum] at cap
  simp_rw [count] at cap
  unfold hexEdges
  omega

def repeats (G : SimpleGraph W) [G.LocallyFinite] :=
  (∑ a ∈ LargeFaces G, largeDegree G a) + ∑ p ∈ Fives G, (largeDegree G p - 1)

include geo in
theorem partition :
    hexEdges G + highFives G + repeats G = (Directions G).card := by
  have places : (Directions G).card = ∑ a ∈ LargeFaces G, ∑ _ ∈ G.neighborFinset a, 1 := by
    simp [Directions, LargeFaces, Finset.card_sigma, card_neighborFinset_eq_degree]
  have atSix (a : W) : (hexRim G a).card = ∑ z ∈ G.neighborFinset a, six G z := by
    unfold six hexRim
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  have countFive : highFives G = ∑ z, if G.degree z = 5 ∧ Touch G z then 1 else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    simp [highFives, Fives, Finset.filter_filter]
  unfold hexEdges repeats
  simp_rw [atSix]
  rw [places, across, across, countFive]
  unfold LargeFaces Fives
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  have := geo.minimum_degree a
  unfold six
  rw [← large_iff]
  split_ifs <;> omega

include geo h in
theorem exposure : 180 + (LargeFaces G).card + 13 * tallExtras G + 2 * repeats G ≤
    13 * highFives G := by
  have part : highFives G + (holes G).card = (Fives G).card :=
    Finset.card_filter_add_card_filter_not (s := Fives G) (p := Touch G)
  have := h.balance
  have := tall_slots G
  have := partition geo
  have := demand geo h
  omega

include h in
theorem reach_bound :
    highFives G ≤ 6 * repeats G + 8 * tallExtras G := by
  have sub : (Fives G).filter (Touch G) ⊆ (LargeFaces G).biUnion (rim_fives G) := by
    intro x m
    obtain ⟨five, v, e, high⟩ := Finset.mem_filter.mp m
    exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, high⟩,
      Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr e.symm, (Finset.mem_filter.mp five).2⟩⟩
  have lower : highFives G ≤ ∑ v ∈ LargeFaces G, (rim_fives G v).card :=
    (Finset.card_le_card sub).trans Finset.card_biUnion_le
  have price (v : W) (m : v ∈ LargeFaces G) :
      (rim_fives G v).card ≤ 6 * largeDegree G v + 8 * (G.degree v - 7) := by
    have high : 7 ≤ G.degree v := (Finset.mem_filter.mp m).2
    have up : (rim_fives G v).card ≤ G.degree v :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (card_neighborFinset_eq_degree G v)
    by_cases sv : G.degree v = 7
    · by_cases t : Touch G v
      · obtain ⟨z, vz, dz⟩ := t
        have small : (rim_fives G v).card < (G.neighborFinset v).card := by
          refine Finset.card_lt_card ⟨Finset.filter_subset _ _, fun le => ?_⟩
          have e := (Finset.mem_filter.mp (le ((G.mem_neighborFinset _ _).mpr vz))).2
          omega
        rw [card_neighborFinset_eq_degree] at small
        have k : 0 < largeDegree G v := large_iff.mpr ⟨z, vz, dz⟩
        omega
      have empty : rim_fives G v = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro z mz
        obtain ⟨l, low⟩ := Finset.mem_filter.mp mz
        exact h.bad v high t (single_seven sv t ((G.mem_neighborFinset _ _).mp l) low)
      simp [empty]
    omega
  have upper := Finset.sum_le_sum price
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at upper
  unfold repeats tallExtras
  omega

include geo h in
theorem sixteen (many : 12 ≤ (LargeFaces G).card) :
    16 ≤ highFives G ∧ 15 + tallExtras G ≤ highFives G := by
  have := exposure geo h
  have := reach_bound h
  omega

end BareRim
end
end FourColor.Augment.Local.Straight.Surround
