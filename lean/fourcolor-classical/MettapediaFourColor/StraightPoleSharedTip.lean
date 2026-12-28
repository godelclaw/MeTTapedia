import MettapediaFourColor.StraightPoleRichEnd

/-!
# A shared pentagon at adjacent sevens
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

open GeometricWheelIndependentHats (seam petal_seam_iff)
open Fin.NatCast

/-- The two triangles abp and bpt. The bound at a is the only bound
on unlisted neighbours. -/
def SharedTip (G : SimpleGraph W) [G.LocallyFinite] : Prop :=
  ∃ a b p t, G.Adj a b ∧ G.Adj a p ∧ G.Adj b p ∧ G.Adj b t ∧ G.Adj p t ∧
    G.degree a = 7 ∧ G.degree b = 7 ∧ G.degree p = 5 ∧ G.degree t = 5 ∧
    ∀ x, G.Adj a x → x ≠ b → G.degree x ≤ 6

include geo in
theorem second_side (ab : G.Adj a b) (ap : G.Adj a p) (bp : G.Adj b p)
    (at' : G.Adj a t) (bt : G.Adj b t) (ax : G.Adj a x) (bx : G.Adj b x)
    (pt : p ≠ t) (px : p ≠ x) : t = x := by
  let s := G.neighborFinset a ∩ G.neighborFinset b
  have two : s.card ≤ 2 := Port.Wheel.Budget.sides geo ab
  have mem {y : W} (h : G.Adj a y) (k : G.Adj b y) : y ∈ s :=
    Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h,(G.mem_neighborFinset _ _).mpr k⟩
  have small : ({p,t} : Finset W) ⊆ s :=
    Finset.insert_subset (mem ap bp) (Finset.singleton_subset_iff.mpr (mem at' bt))
  have eq := Finset.eq_of_subset_of_card_le small (by rw [Finset.card_pair pt]; exact two)
  have incl := mem ax bx
  rw [← eq,Finset.mem_insert,Finset.mem_singleton] at incl
  exact (incl.resolve_left px.symm).symm

theorem private_side (d : G.Dart) (hub : G.degree d.fst = 2+5)
    (i : Index 2)
    (left : G.Adj (places R d (i-1)) t) (right : G.Adj (places R d i) t)
    (five : G.degree t = 5) : G.degree (seam R geo d hub (-i)) = 5 := by
  have outside : seam R geo d hub (-i) ≠ d.fst :=
    WheelHatReading.hat_ne_hub R d geo.cyclic hub geo.triangular
      (fun j => geo.minimum_degree (petal R d j)) _
  have edge : G.Adj (places R d (i-1)) (places R d i) := by
    simpa only [sub_add_cancel] using places_adj geo d hub (i-1)
  have other : seam R geo d hub (-i) = t :=
    second_side geo edge (petal_adjacent R d _).symm (petal_adjacent R d _).symm
      ((petal_seam_iff R geo d hub _ _).mpr (.inr (by abel)))
      ((petal_seam_iff R geo d hub _ _).mpr (.inl rfl)) left right outside.symm
      (by intro eq; rw [← eq,hub] at five; contradiction)
  exact other ▸ five

end
end FourColor.Augment.Local.Straight.Surround
