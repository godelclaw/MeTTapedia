import MettapediaFourColor.StraightPolePentagonShare

/-!
# Each large to hexagonal edge provides two half-incidences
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


def bigAlong (G : SimpleGraph W) [G.LocallyFinite] (z : W) :=
  (LargeFaces G).filter fun a => G.Adj a z

def hexRim (G : SimpleGraph W) [G.LocallyFinite] (a : W) :=
  (G.neighborFinset a).filter fun z => G.degree z = 6

include geo in
theorem covered_shares (cov : Covered G) (z : W) :
    (nearBare G z).card * halfShare G z ≤
      if G.degree z = 6 then 2 * (bigAlong G z).card else 0 := by
  by_cases zero : (nearBare G z).card = 0
  · simp [zero]
  obtain ⟨p,m⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero zero)
  obtain ⟨hp,zp⟩ := near_iff.mp m
  have hex := bare_hex geo cov hp.1 hp.2 zp.symm
  rw [if_pos hex]
  have mem (a) (za : G.Adj z a) (ha : 7 ≤ G.degree a) : a ∈ bigAlong G z :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩,za.symm⟩
  unfold halfShare
  split
  next joint =>
    obtain ⟨a,b,ne,za,ha,zb,hb⟩ := joint
    have := (near_hexagon geo cov hex za ha).2 b zb hb ne
    have := Finset.one_lt_card_iff.mpr ⟨a,b,mem a za ha,mem b zb hb,ne⟩
    omega
  · obtain ⟨a,za,ha⟩ := sees cov hp.1 hp.2 zp.symm
    have := near_two geo cov hex za ha.1
    have := Finset.card_pos.mpr ⟨a,mem a za ha.1⟩
    split <;> omega

theorem hex_account :
    (∑ z, if G.degree z = 6 then 2 * (bigAlong G z).card else 0) =
      2 * ∑ a ∈ LargeFaces G, (hexRim G a).card := by
  have read (z : W) :
      (if G.degree z = 6 then 2 * (bigAlong G z).card else 0) =
        ∑ a ∈ LargeFaces G, if G.Adj a z ∧ G.degree z = 6 then 2 else 0 := by
    by_cases h : G.degree z = 6
    · simp only [h,if_true,and_true,← Finset.sum_filter,Finset.sum_const,smul_eq_mul,
        bigAlong,Nat.mul_comm]
    simp [h]
  simp_rw [read]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have eq : Finset.univ.filter (fun z => G.Adj a z ∧ G.degree z = 6) = hexRim G a := by
    ext z
    simp [hexRim]
  rw [← Finset.sum_filter,eq,Finset.sum_const,smul_eq_mul,Nat.mul_comm]

end
end FourColor.Augment.Local.Straight.Surround
