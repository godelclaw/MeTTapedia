import MettapediaFourColor.StraightPoleHingeBranches
import MettapediaFourColor.StraightPoleStarCluster

/-!
# A triangle with a third pentagon attached to one corner
-/
namespace FourColor.Augment.Local.Straight.Surround.Hinge.Branch
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open Port.Wheel.Parallel Port.Dual Port.Dual.Moment Port.Wheel.Parallel.Junction
open Plate EndCount LeafPay
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

variable {W : Type} [Fintype W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {p a b c d h g x y z u v t q w e i j k l : W}

open Port.Wheel Parallel Ternary EvenWheelBoundaryReading

/-- Only neighbours of a pentagon are restricted. -/
def RegularAtFives (G : SimpleGraph W) [G.LocallyFinite] :=
  ∀ p, G.degree p = 5 → Clean G p

/-- The diagram arguments use the neighbour constraint only on
pentagons that lie in a triangle of pentagons. -/
def RegularAtTriangles (G : SimpleGraph W) [G.LocallyFinite] :=
  ∀ p, G.degree p = 5 → Triangle G p → Clean G p

/-- A bonus is earned on the strength of the neighbours of this wing alone. -/
structure Tag (G : SimpleGraph W) [G.LocallyFinite] (p : W) : Prop where
  triangle : Triangle G p
  limit : (atFives G p).card ≤ 2
  clear : Clean G p

/-- All three pentagons must qualify for the reservation across a branch. -/
def Eligible (G : SimpleGraph W) [G.LocallyFinite] (z : W) :=
  z ∈ centres G ∧ Clean G z ∧ ∀ x ∈ band G z, Clean G x

def Attached (G : SimpleGraph W) [G.LocallyFinite] (x y : W) :=
  ∃ z, Eligible G z ∧ G.Adj x z ∧ G.Adj y z

theorem flip (a : Attached G x y) : Attached G y x := by
  obtain ⟨z, dz, xz, yz⟩ := a
  exact ⟨z, dz, yz, xz⟩

theorem attached_bump (a : Attached G x y) : Bump G x y := by
  obtain ⟨z, dz, xz, yz⟩ := a
  exact ⟨z, xz, yz, (mem_centre.mp dz.1).1⟩

omit [Fintype W] in
theorem tag_bump (t : Tag G p) (e : G.Adj p x) (dx : G.degree x = 5) : Bump G p x := by
  obtain ⟨⟨a, b, pa, pb, ab, da, db⟩, bound, _⟩ := t
  rcases third pa pb da db ab.ne bound e dx with rfl | rfl
  · exact ⟨b, pb, ab, db⟩
  exact ⟨a, pa, ab.symm, da⟩

omit [Fintype W] in
theorem third_band (m : x ∈ band G p) (n : y ∈ band G p) (e : x ≠ y)
    (bound : (band G p).card ≤ 2) (u : z ∈ band G p) : z = x ∨ z = y := by
  have sub : ({x, y} : Finset W) ⊆ band G p := by simp [Finset.insert_subset_iff, m, n]
  have eq := Finset.eq_of_subset_of_card_le sub (by simpa [e] using bound)
  simpa [← eq] using u

include geo

/-- Every further pentagonal neighbour of a branch neighbour lies in
the same star. This is the geometric small-move exclusion. -/
theorem shut (guard : Guards R) (blocked : ¬SmallMove geo)
    (clean : Clean G p) (cp : p ∈ centres G) (px : G.Adj p x) (dx : G.degree x = 5)
    (xy : G.Adj x y) (dy : G.degree y = 5) (ne : p ≠ y) : G.Adj p y := by
  obtain ⟨dp, many⟩ := mem_centre.mp cp
  obtain ⟨_, d, rfl, word⟩ := branch_shape geo guard dp many
  have fit (i : Index 0) : G.degree (places R d i) = twig.width i + 4 := by
    have bd : ¬8 ≤ G.degree (places R d i) := by
      rcases clean (places R d i) (petal_adjacent R d _) with a | a <;> omega
    have read := tier_of (geo.minimum_degree (places R d i))
    have same : twig.width i + 4 = branchTag i := by fin_cases i <;> decide +kernel
    rw [same]
    have w := word i
    unfold branchTag at w ⊢
    split
    · rename_i h
      simp only [h, ↓reduceIte] at w
      have := read.2.2.mp w
      omega
    · rename_i h
      simp only [h, ↓reduceIte] at w
      exact read.1.mp w
  exact twig_closed geo blocked d dp fit dx px xy dy ne

theorem wing (guard : Guards R) (blocked : ¬SmallMove geo)
    (clean : Clean G z) (cz : z ∈ centres G)
    (px : G.Adj p x) (pz : G.Adj p z) (xz : G.Adj x z)
    (dp : G.degree p = 5) (dx : G.degree x = 5) : (atFives G p).card ≤ 2 := by
  have dz := (mem_centre.mp cz).1
  have S : atFives G p ⊆ {x, z} := by
    intro w mw
    obtain ⟨pw, dw⟩ := mem_atFives.mp mw
    by_cases ne : z = w
    · simp [ne]
    have zw := shut geo guard blocked clean cz pz.symm dp pw dw ne
    have first := in_band.mpr ⟨pz.symm, dp, x, xz.symm, px, dx⟩
    have second := in_band.mpr ⟨xz.symm, dx, p, pz.symm, px.symm, dp⟩
    have third' := in_band.mpr ⟨zw, dw, p, pz.symm, pw.symm, dp⟩
    rcases third_band first second px.ne (band_small geo guard dz) third' with rfl | rfl
    · exact (pw.ne rfl).elim
    simp
  exact (Finset.card_le_card S).trans (by simp [xz.ne])

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
