import MettapediaFourColor.StraightPoleLeastAt

/-!
# Counting the large contacts of one rim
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

variable {c u : W}


open Port.Wheel Parallel Ternary

open Station
variable {n : ℕ}

omit [Fintype W] in
theorem tier_of (min : 5 ≤ G.degree a) :
    (tier (station G a) = 5 ↔ G.degree a = 5) ∧
    (tier (station G a) = 6 ↔ G.degree a = 6) ∧
    (tier (station G a) = 7 ↔ 7 ≤ G.degree a) := by
  unfold station
  split_ifs <;> simp_all [tier]
  omega

omit [Fintype W] in
theorem sole_iff : station G a = soleFive ↔ G.degree a = 5 ∧ Touch G a ∧ ¬JointAt G a := by
  unfold station
  split_ifs <;> simp_all

omit [Fintype W] in
theorem top_iff (min : 5 ≤ G.degree a) : station G a = topSite ↔ 7 ≤ G.degree a := by
  unfold station
  split_ifs <;> simp_all
  omega

omit [Fintype W] in
theorem large_iff : 0 < largeDegree G a ↔ Touch G a := by
  rw [largeDegree,Finset.card_pos]
  simp [Finset.Nonempty,Touch]

omit [Fintype W] in
theorem joint_iff : 2 ≤ largeDegree G a ↔ JointAt G a := by
  rw [largeDegree,show ∀ m : ℕ, 2 ≤ m ↔ 1 < m by omega,Finset.one_lt_card]
  simp only [Finset.mem_filter,mem_neighborFinset,JointAt]
  constructor
  · rintro ⟨p,⟨ap,hp⟩,q,⟨aq,hq⟩,ne⟩
    exact ⟨p,q,ne,ap,hp,aq,hq⟩
  rintro ⟨p,q,ne,ap,hp,aq,hq⟩
  exact ⟨p,⟨ap,hp⟩,q,⟨aq,hq⟩,ne⟩

def rowTier (R : Data G) (d : G.Dart) (i : Index n) :=
  tier (station G (places R d i))

variable (d : G.Dart) (deg : G.degree d.fst = n + 5)
include geo deg

theorem read_tops :
    tops (n := n) (rowTier R d) = largeDegree G d.fst := by
  let c (v) : ℕ := if 7 ≤ G.degree v then 1 else 0
  have eq : largeDegree G d.fst = ∑ v ∈ G.neighborFinset d.fst, c v := by
    unfold c largeDegree
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
  rw [eq,around_sum d deg geo.cyclic]
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight (1 : Index n)) (fun i => c (places R d i))).symm
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [rowTier,(tier_of (geo.minimum_degree (places R d i))).2.2,c]

theorem safe_rim (i : Index n) (l : rowTier R d i = 7)
    (r : rowTier R d (i+1+1) = 7) :
    station G (places R d (i+1)) ≠ soleFive := by
  intro single
  exact (sole_iff.mp single).2.2 ⟨_,_,places_ne geo d deg i,(places_adj geo d deg i).symm,
    (tier_of (geo.minimum_degree _)).2.2.mp l,places_adj geo d deg _,
    (tier_of (geo.minimum_degree _)).2.2.mp r⟩

theorem least_rim (small : station G d.fst ≠ topSite) :
    leastSum (n := n) (station G d.fst) (rowTier R d) ≤ proceeds G d.fst := by
  rw [receipt_rim geo d deg]
  exact Finset.sum_le_sum fun i _ => least_at _ _ _ _ small (safe_rim geo d deg i)

end
end FourColor.Augment.Local.Straight.Surround
