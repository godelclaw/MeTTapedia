import MettapediaFourColor.StraightPoleNearTwo

/-!
# Share pentagons and pay for hexagons from large neighbours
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


def JointAt (G : SimpleGraph W) [G.LocallyFinite] (z : W) :=
  ∃ a b, a ≠ b ∧ G.Adj z a ∧ 7 ≤ G.degree a ∧ G.Adj z b ∧ 7 ≤ G.degree b

def slot (G : SimpleGraph W) [G.LocallyFinite] (z : W) : ℕ :=
  if G.degree z = 5 then (if JointAt G z then 5 else 10)
  else if G.degree z = 6 then (if JointAt G z then 1 else 4) else 0

def pays (G : SimpleGraph W) [G.LocallyFinite] (z a : W) : ℕ :=
  if G.Adj a z then slot G z else 0

omit [Fintype W] in
theorem slot_le : slot G z ≤ 10 := by unfold slot; split_ifs <;> omega

theorem pays_one (za : G.Adj z a) (ha : 7 ≤ G.degree a) :
    slot G z ≤ ∑ v ∈ LargeFaces G, pays G z v := by
  have h := Finset.single_le_sum (f := pays G z) (fun _ _ => Nat.zero_le _)
    (show a ∈ LargeFaces G from Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩)
  simpa [pays,za.symm] using h

theorem pays_joint (joint : JointAt G z) :
    2 * slot G z ≤ ∑ v ∈ LargeFaces G, pays G z v := by
  obtain ⟨a,b,ab,za,ha,zb,hb⟩ := joint
  have sub : ({a,b} : Finset W) ⊆ LargeFaces G := by
    intro i m
    simp only [Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl <;> simp [LargeFaces,ha,hb]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset sub)
  simp [ab,pays,za.symm,zb.symm,two_mul]

theorem pays_five (d : G.degree z = 5) (t : Touch G z) :
    10 ≤ ∑ v ∈ LargeFaces G, pays G z v := by
  by_cases joint : JointAt G z
  · exact le_trans (by simp [slot,d,joint]) (pays_joint joint)
  obtain ⟨a,za,ha⟩ := t
  exact le_trans (by simp [slot,d,joint]) (pays_one za ha)

include geo in
theorem meets_required (cov : Covered G) (z : W) :
    required G z ≤ ∑ v ∈ LargeFaces G, pays G z v := by
  unfold required
  by_cases emp : nearBare G z = ∅
  · rw [emp,Finset.card_empty,mul_zero,Nat.add_zero]
    split
    · next h => exact pays_five h.1 h.2
    exact Nat.zero_le _
  obtain ⟨p,h⟩ := Finset.nonempty_iff_ne_empty.mpr emp
  obtain ⟨bp,zp⟩ := near_iff.mp h
  have dz := bare_hex geo cov bp.1 bp.2 zp.symm
  obtain ⟨a,za,ha⟩ := sees cov bp.1 bp.2 zp.symm
  by_cases joint : JointAt G z
  · refine le_trans ?_ (pays_joint joint)
    have one : (nearBare G z).card ≤ 1 := by
      obtain ⟨x,y,n,zx,hx,zy,hy⟩ := joint
      exact (near_hexagon geo cov dz zx hx).2 y zy hy n
    simp [slot,dz,joint]
    omega
  refine le_trans ?_ (pays_one za ha.1)
  have := near_two geo cov dz za ha.1
  simp [slot,dz,joint]
  omega

end
end FourColor.Augment.Local.Straight.Surround
