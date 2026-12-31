import MettapediaFourColor.StraightIsolatedName
import MettapediaFourColor.StraightPoleStairAt
import MettapediaFourColor.StraightPoleStripRules

/-!
# Spacing on either side of an exceptional vertex
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Port.Wheel.Parallel.Junction Plate Hinge.Branch Station
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
open Port.Wheel Parallel Ternary

variable {W : Type} [Fintype W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {v : W} {n : ℕ}


variable (h : StripRules R)
include geo h

theorem no_overlap {a z t v : W} (high : 7 ≤ G.degree a) (az : G.Adj a z)
    (zt : G.Adj z t) (ta : G.Adj t a)
    (sides : ∀ w, G.Adj t w → G.Adj w a → w = z ∨ w = v)
    (l : LastSite G z t) (r : LastSite G t v) : False := by
  have b : SingleSite G a t := by
    obtain ⟨p,hp,e,miss⟩ := l
    obtain ⟨q,hq,f,off⟩ := r
    refine ⟨_,hq,f,?_⟩
    intro w tw wa wq
    rcases sides w tw wa with rfl|rfl
    · have eq : p = q := by
        by_contra ne
        exact h.alone ⟨hp,hq,ne,_,e.symm,wq.symm⟩
      exact miss (eq.symm ▸ f)
    exact off wq
  rcases geo.triangle_facial _ _ _ az zt ta with step|step
  · obtain ⟨_,chart,_⟩ := stair_at geo h.cov h.alone high step l b
    exact h.short chart
  obtain ⟨_,chart,_⟩ := stair_at (Plate.reflect_geo geo) h.cov h.alone high
    (Plate.reflect_corner.mpr step) l b
  exact h.backShort chart

variable (d : G.Dart) (num : G.degree d.fst = n + 5) (high : 7 ≤ G.degree d.fst)
local notation "z" => (places R d : Index n → W)
include num

omit h [Fintype W] in
theorem sides_at [Finite W] (i : Index n) (w : W) (e : G.Adj (z i) w) (a : G.Adj w d.fst) :
    w = z (i-1) ∨ w = z (i+1) := by
  obtain ⟨k,hk⟩ := WheelNeighborhood.covers R d geo.cyclic (n := n+5) num a.symm
  have eq : z (-k) = w := by rw [places,neg_neg]; exact hk
  rw [← eq,around_adj geo d num] at e
  rw [← eq]
  rcases e with q|q
  · exact Or.inr (congrArg z q)
  exact Or.inl (congrArg z (by rw [q,add_sub_cancel_right]))

include high in
theorem spaced (i : Index n) :
    (¬ (LastSite G (z i) (z (i+1)) ∧ LastSite G (z (i+1)) (z (i+1+1)))) ∧
    (¬ (LastSite G (z i) (z (i-1)) ∧ LastSite G (z (i+1)) (z i))) := by
  have adj (j : Index n) : G.Adj d.fst (z j) := by
    have e := (spoke R d j).adj
    rw [spoke_centre] at e
    exact e
  have e := (around_adj geo d num i (i+1)).mpr (.inl rfl)
  constructor
  · rintro ⟨l,r⟩
    apply no_overlap geo h high (adj i) e (adj (i+1)).symm _ l r
    simpa using sides_at geo d num (i+1)
  rintro ⟨r,l⟩
  exact no_overlap geo h high (adj (i+1)) e.symm (adj i).symm
    (fun w a b => (sides_at geo d num i w a b).symm) l r


end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
