import MettapediaFourColor.StraightPoleNoPartner

/-!
# A separate charge for each neighbour of a bare pentagon
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Fintype W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

attribute [local instance] Classical.propDecidable

variable {a b z t : W}

variable {c d u : W}


/-- Distinct bare pentagons have disjoint neighbourhoods. -/
def ApartBare (G : SimpleGraph W) [G.LocallyFinite] :=
  ∀ ⦃p q⦄, ¬Partner G p q

include geo in
theorem exclusive (cov : Covered G) (alone : ApartBare G) (z : W) :
    required G z ≤ (if G.degree z = 5 ∧ Touch G z then 10 else 0) +
      (if G.degree z = 6 then 2 * (bigAlong G z).card else 0) := by
  unfold required
  refine Nat.add_le_add (Nat.le_refl _) ?_
  by_cases small : (nearBare G z).card = 0
  · rw [small,mul_zero]
    exact Nat.zero_le _
  obtain ⟨p,h⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero small)
  obtain ⟨bp,zp⟩ := near_iff.mp h
  have one : (nearBare G z).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x u y v
    obtain ⟨hx,zx⟩ := near_iff.mp u
    obtain ⟨hy,zy⟩ := near_iff.mp v
    by_contra n
    exact alone ⟨hx,hy,n,z,zx.symm,zy.symm⟩
  rw [ite_eq_left (bare_hex geo cov bp.1 bp.2 zp.symm)]
  obtain ⟨a,za,ha⟩ := sees cov bp.1 bp.2 zp.symm
  have m : a ∈ bigAlong G z :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha.1⟩,za.symm⟩
  exact Nat.mul_le_mul_left 2 (one.trans (Finset.card_pos.mpr ⟨a,m⟩))

include geo in
theorem five_demand (cov : Covered G) (alone : ApartBare G) :
    5 * (Fives G).card ≤ hexEdges G + 5 * highFives G := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun z _ => exclusive geo cov alone z
  rw [required_total,Finset.sum_add_distrib,hex_account,← Finset.sum_filter,
    Finset.sum_const,smul_eq_mul] at h
  have yes : Finset.univ.filter (fun z => G.degree z = 5 ∧ Touch G z) =
      (Fives G).filter (Touch G) := by simp [Fives,Finset.filter_filter]
  rw [yes] at h
  unfold hexEdges highFives
  omega

include geo in
theorem thirty (cov : Covered G) (alone : ApartBare G)
    (euler : (Fives G).card + 6 * (LargeFaces G).card = (Directions G).card + 12)
    (avoid : ∀ a, G.degree a = 7 → ¬Touch G a →
      ∀ p, G.Adj a p → G.degree p ≠ 5) :
    30 + tallExtras G ≤ sevenCount G + 2 * (exposedFives G).card := by
  have := five_demand geo cov alone
  have := tall_slots G
  have := hex_high_disjoint G
  have := discounted avoid
  have := tall_sevens G
  omega

end
end FourColor.Augment.Local.Straight.Surround
