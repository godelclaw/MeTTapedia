import MettapediaFourColor.StraightPoleExactFives

/-!
# What a small saving forces at the next rim position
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


theorem at_five (d : G.degree y = 5) (t : Touch G y) :
    save G y = if JointAt G y then 5 else 0 := by
  simp only [save,spend,slot,required,d,t,ite_true,and_self]
  split <;> omega

theorem at_large (d : 7 ≤ G.degree y) : save G y = 10 := by
  have b := loss_le_save (G := G) (z := y)
  rw [full_loss d] at b
  exact le_antisymm (Nat.sub_le _ _) b

variable (h : Guards R) (high : 7 ≤ G.degree a)

include h in
theorem not_five_cost (low : 6 ≤ G.degree y) : 8 ≤ save G y := by
  rcases low.eq_or_lt with k|k
  · exact hex_eight h.alone k.symm
  rw [at_large k]
  decide

include geo h high

theorem rim_spectrum (ay : G.Adj a y) :
    save G y = 0 ∨ save G y = 5 ∨ save G y = 8 ∨ save G y = 9 ∨ save G y = 10 := by
  rcases (geo.minimum_degree y).eq_or_lt with k|k
  · rw [at_five k.symm ⟨_,ay.symm,high⟩]
    split <;> simp
  have := not_five_cost h k
  have : save G y ≤ 10 := Nat.sub_le _ _
  omega

theorem flank_if_paid (ap : G.Adj a p) (ay : G.Adj a y) (aq : G.Adj a q)
    (yp : G.Adj y p) (yq : G.Adj y q) (ne : p ≠ q)
    (paid : save G y = 8 ∨ save G y = 9) (cheap : save G p < 8) :
    save G y = 9 ∧ 5 ≤ save G p ∧ 8 ≤ save G q := by
  have dp : G.degree p = 5 :=
    (geo.minimum_degree _).eq_or_lt.resolve_right (fun k => cheap.not_ge (not_five_cost h k))
      |>.symm
  have dy : G.degree y = 6 := by
    have := geo.minimum_degree y
    by_cases small : G.degree y = 5
    · have eq := at_five small (show Touch G y from ⟨_,ay.symm,high⟩)
      split at eq <;> omega
    by_contra n
    have := at_large (show 7 ≤ G.degree y by omega)
    omega
  have ask : (nearBare G y).Nonempty := by
    by_contra! empty
    have ten : save G y = 10 := by simp [save,spend,required,empty,dy]
    omega
  obtain ⟨b,hb⟩ := ask
  obtain ⟨dq,sy,sp⟩ := flank_needs_two geo h.cov h.stop h.closed high ap ay aq yp yq ne dp dy hb
  have ny := loss_le_save (G := G) (z := y)
  simp [loss,slot,dy,sy] at ny
  exact ⟨by omega,(joint_loss sp).trans loss_le_save,not_five_cost h dq.ge⟩

end
end FourColor.Augment.Local.Straight.Surround
