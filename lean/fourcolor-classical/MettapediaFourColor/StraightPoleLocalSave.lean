import MettapediaFourColor.StraightPoleTwoFlanks

/-!
# Unused units at a single position with both flanks visible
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

omit [Fintype W] in
theorem pent_le (x : W) : pent G x ≤ 1 := by unfold pent; split <;> decide

include geo in
theorem save_hex (cov : Covered G) (guard : Protected G) (high : 7 ≤ G.degree a)
    (ap : G.Adj a p) (az : G.Adj a z) (aq : G.Adj a q)
    (zp : G.Adj z p) (zq : G.Adj z q) (ne : p ≠ q) (dz : G.degree z = 6) :
    6 + 2 * pent G p + 2 * pent G q ≤ save G z := by
  have two := near_two geo cov dz az.symm high
  have s (hp : G.degree p = 5) := one_flank geo cov dz az.symm high zp ap hp
  have t (hq : G.degree q = 5) := one_flank geo cov dz az.symm high zq aq hq
  have both (hp : G.degree p = 5) (hq : G.degree q = 5) : (nearBare G z).card = 0 := by
    have joint := guard high ap az aq zp zq ne hp dz.le hq
    rw [two_flanks geo cov dz az.symm high zp ap zq aq ne hp hq joint,Finset.card_empty]
  have upper : spend G z ≤ 2 * (nearBare G z).card := by
    refine le_trans (min_le_right _ (required G z)) ?_
    simp [required,dz]
  unfold save pent
  split_ifs with hp hq hq
  · have := both hp hq
    omega
  · have := s hp
    omega
  · have := t hq
    omega
  omega

/-- Each pentagon with two pentagonal flanks leaves five units.
A nonpentagon leaves six, plus two for each pentagonal flank. -/
def LocalSave (p y q l : ℕ) :=
  p ≤ 1 ∧ y ≤ 1 ∧ q ≤ 1 ∧
  (y = 0 → 6 + 2*p + 2*q ≤ l) ∧ (p = 1 → y = 1 → q = 1 → 5 ≤ l)

include geo in
theorem save_at (cov : Covered G) (guard : Protected G) (high : 7 ≤ G.degree a)
    (ap : G.Adj a p) (az : G.Adj a z) (aq : G.Adj a q)
    (zp : G.Adj z p) (zq : G.Adj z q) (ne : p ≠ q) :
    LocalSave (pent G p) (pent G z) (pent G q) (save G z) := by
  have hp := pent_le (G := G) p
  have hq := pent_le (G := G) q
  refine ⟨hp,pent_le _,hq,?_,?_⟩
  · intro h
    by_cases six : G.degree z = 6
    · exact save_hex geo cov guard high ap az aq zp zq ne six
    have low := geo.minimum_degree z
    have big : 7 ≤ G.degree z := by unfold pent at h; split at h <;> omega
    exact le_trans (by omega) ((full_loss big).ge.trans loss_le_save)
  intro x y w
  apply le_trans (joint_loss _) loss_le_save
  apply guard high ap az aq zp zq ne
  all_goals unfold pent at x y w; split_ifs at x y w; omega

end
end FourColor.Augment.Local.Straight.Surround
