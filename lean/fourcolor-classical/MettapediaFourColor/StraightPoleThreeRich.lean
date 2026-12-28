import MettapediaFourColor.StraightPoleTwenty

/-!
# Three large vertices cannot be paired off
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


theorem three_unpaired (three : (LargeFaces G).card = 3)
    (pair : ∀ a ∈ LargeFaces G, ∃! b, G.Adj a b ∧ 7 ≤ G.degree b) : False := by
  obtain ⟨x,y,z,xy,xz,yz,eq⟩ := Finset.card_eq_three.mp three
  have mx : x ∈ LargeFaces G := by simp [eq]
  have my : y ∈ LargeFaces G := by simp [eq]
  have mz : z ∈ LargeFaces G := by simp [eq]
  obtain ⟨b,⟨xb,hb⟩,uniq⟩ := pair x mx
  have mb : b ∈ LargeFaces G := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩
  have odd (c) (mc : c ∈ LargeFaces G) (cx : c ≠ x) (cb : c ≠ b)
      (all : ∀ d ∈ LargeFaces G, d = x ∨ d = b ∨ d = c) : False := by
    obtain ⟨d,⟨cd,hd⟩,_⟩ := pair c mc
    have hc := (Finset.mem_filter.mp mc).2
    rcases all d (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd⟩) with rfl|rfl|rfl
    · exact cb (uniq c ⟨cd.symm,hc⟩)
    · exact cx ((pair _ mb).unique ⟨cd.symm,hc⟩ ⟨xb.symm,(Finset.mem_filter.mp mx).2⟩)
    exact cd.ne rfl
  have atb := mb
  simp only [eq,Finset.mem_insert,Finset.mem_singleton] at atb
  rcases atb with h|rfl|rfl
  · exact xb.ne h.symm
  · exact odd z mz xz.symm yz.symm (by simp [eq])
  exact odd y my xy.symm yz (by simp [eq])

include geo in
theorem three_rich (cov : Covered G)
    (euler : (Fives G).card + 6 * (LargeFaces G).card = (Directions G).card + 12)
    (bad : ∀ x, ¬FitsRim R x) (few : (LargeFaces G).card ≤ 3) : ∃ v, Rich G v := by
  by_contra! no
  have small := loss_budget geo cov euler
  have each (v) (m : v ∈ LargeFaces G) :=
    twenty_or_rich geo bad (Finset.mem_filter.mp m).2 (no v)
  have pay := Finset.sum_le_sum (s := LargeFaces G) fun v m => (each v m).1
  rw [Finset.sum_const,smul_eq_mul] at pay
  have three : (LargeFaces G).card = 3 := by omega
  apply three_unpaired three
  intro v m
  apply (each v m).2
  have other := Finset.sum_le_sum (s := (LargeFaces G).erase v) fun u h =>
    (each u (Finset.mem_of_mem_erase h)).1
  rw [Finset.sum_const,smul_eq_mul,Finset.card_erase_of_mem m] at other
  rw [← Finset.add_sum_erase _ _ m] at small
  omega

end
end FourColor.Augment.Local.Straight.Surround
