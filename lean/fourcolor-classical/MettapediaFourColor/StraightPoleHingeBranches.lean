import MettapediaFourColor.StraightPoleHingeSource

/-!
# The missing units localize at a branch or an exceptional edge

The union below deliberately allows overlaps. Any individual
triangle can be charged only once on the pentagon side, even if
there are several nearby branches.
-/
namespace FourColor.Augment.Local.Straight.Surround.Hinge
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open Port.Wheel.Parallel Port.Dual Port.Dual.Moment Port.Wheel.Parallel.Junction
open Plate EndCount LeafPay
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

variable {W : Type} [Fintype W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {p a b c d h g x y z u v t : W}

open Port.Height.Flood

def centres (G : SimpleGraph W) [G.LocallyFinite] :=
  (Fives G).filter fun p => 3 ≤ (atFives G p).card

open Classical in
def covered (G : SimpleGraph W) [G.LocallyFinite] :=
  centres G ∪ (centres G).biUnion (band G)

def outside (G : SimpleGraph W) [G.LocallyFinite] :=
  ∑ p ∈ Fives G, if Clean G p then 0 else loss G p

theorem mem_centre : p ∈ centres G ↔ G.degree p = 5 ∧ 3 ≤ (atFives G p).card := by
  simp [centres, Fives]

theorem present (clean : Clean G p) (dp : G.degree p = 5)
    (missing : p ∉ covered G) (nonempty : 0 < (band G p).card) : Badge G p := by
  classical
  have hp : (atFives G p).card ≤ 2 := by
    by_contra! h
    exact missing (Finset.mem_union.mpr (.inl (mem_centre.mpr ⟨dp, h⟩)))
  obtain ⟨y, hy⟩ := Finset.card_pos.mp nonempty
  obtain ⟨py, dy, z, pz, yz, dz⟩ := in_band.mp hy
  refine ⟨clean, ⟨y, z, py, pz, yz, dy, dz⟩, ?_⟩
  intro t pt dt
  have bump : Bump G p t := by
    rcases third py pz dy dz yz.ne hp pt dt with rfl | rfl
    · exact ⟨z, pz, yz, dz⟩
    exact ⟨y, py, yz.symm, dy⟩
  refine ⟨bump, ?_⟩
  by_contra! many
  exact missing (Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr
    ⟨t, mem_centre.mpr ⟨dt, many⟩, reverse (in_band.mpr ⟨pt, dt, bump⟩) dp⟩)))

include geo
theorem covered_card (guard : Guards R) : (covered G).card ≤ 3 * (centres G).card := by
  classical
  have b := Finset.sum_le_sum (s := centres G) fun p e =>
    band_small geo guard (mem_centre.mp e).1
  rw [Finset.sum_const, smul_eq_mul] at b
  have c := Finset.card_biUnion_le (s := centres G) (t := band G)
  have a := Finset.card_union_le (centres G) ((centres G).biUnion (band G))
  unfold covered
  omega

theorem upper_shortage (guard : Guards R) :
    shortage G ≤ outside G + 2 * (covered G).card := by
  have bounds (p) (dp : G.degree p = 5) : loss G p ≤
      (if Clean G p then 0 else loss G p) + (if p ∈ covered G then 2 else 0) := by
    by_cases c : Clean G p
    · obtain ⟨b, f⟩ := clean_loss geo guard dp c
      have := band_small geo guard dp
      by_cases m : p ∈ covered G
      · rw [ite_eq_left c, ite_eq_left m]
        omega
      rw [ite_eq_left c, ite_eq_right m]
      by_cases h : 0 < (band G p).card
      · rw [f (present c dp m h)]
      omega
    rw [ite_eq_right c]
    exact Nat.le_add_right _ _
  have s := Finset.sum_le_sum (s := Fives G) fun p hp => bounds p (Finset.mem_filter.mp hp).2
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul] at s
  have sub : ((Fives G).filter fun p => p ∈ covered G) ⊆ covered G :=
    fun _ e => (Finset.mem_filter.mp e).2
  have := Finset.card_le_card sub
  unfold shortage outside
  omega

theorem branch_bound (still : Still R) :
    120 + margin G ≤ outside G + 6 * (centres G).card := by
  have a := upper_shortage geo still.guards
  have b := covered_card geo still.guards
  have c := Hinge.euler geo still
  omega

/-- There is no restriction on the number of unbranched triangles,
the length of the rest of the map, or degrees away from pentagons. -/
theorem twenty (still : Still R) (clean : ∀ p, G.degree p = 5 → Clean G p) :
    20 ≤ (centres G).card := by
  have z : outside G = 0 := Finset.sum_eq_zero fun p e =>
    ite_eq_left (clean p (Finset.mem_filter.mp e).2)
  have b := branch_bound geo still
  omega

end
end FourColor.Augment.Local.Straight.Surround.Hinge
