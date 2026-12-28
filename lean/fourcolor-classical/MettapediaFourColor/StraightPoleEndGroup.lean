import MettapediaFourColor.StraightPoleEndBranch

/-!
# At most six lost directions per active centre and its active neighbours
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

namespace EndCount
open scoped Classical
def group (G : SimpleGraph W) [G.LocallyFinite] (p : W) := insert p (inFive G (low G) p)

theorem member (ps : p ∈ low G) : x ∈ group G p ↔ x ∈ low G ∧ (x = p ∨ G.Adj p x) := by
  simp only [group,Finset.mem_insert,inFive,Finset.mem_filter]
  constructor
  · rintro (rfl|⟨xs,e⟩)
    · exact ⟨ps,.inl rfl⟩
    exact ⟨xs,.inr e⟩
  rintro ⟨xs,rfl|e⟩
  · exact .inl rfl
  exact .inr ⟨xs,e⟩

theorem together (rule : Closes G) (ps : p ∈ low G)
    (xs : x ∈ group G p) (ys : y ∈ group G p) (ne : x ≠ y) : G.Adj x y := by
  obtain ⟨mx,rfl|px⟩ := (member ps).mp xs
  · exact ((member ps).mp ys).2.resolve_left (Ne.symm ne)
  obtain ⟨my,rfl|py⟩ := (member ps).mp ys
  · exact px.symm
  obtain ⟨cp,seen⟩ := mem_low.mp ps
  exact rule p cp.1 seen _ _ px py (mem_low.mp mx).1 (mem_low.mp my).1 ne

include geo in
theorem group_loss (h : Guards R) (blocked : ¬SmallMove geo)
    (rule : Closes G) (ps : p ∈ low G) :
    ∑ x ∈ group G p, loss G x ≤ 6 := by
  have two := inFive_core (low G) (branch_leaf geo h blocked)
    (fun _ m => (mem_low.mp m).1.1) (fun _ m => (mem_low.mp m).1.2) ps (mem_low.mp ps).2
  have size : (group G p).card ≤ 3 := (Finset.card_insert_le _ _).trans (by omega)
  by_cases large : ∃ x ∈ group G p, 3 ≤ (atFives G x).card
  · obtain ⟨x,hx,many⟩ := large
    have one : ∀ y ∈ (group G p).erase x, loss G y ≤ 1 := by
      intro y hy
      obtain ⟨ne,my⟩ := Finset.mem_erase.mp hy
      exact beside_branch geo h blocked ((member ps).mp hx).1 many (together rule ps hx my ne.symm)
        (mem_low.mp ((member ps).mp my).1).1
    have total := Finset.sum_le_sum one
    rw [Finset.sum_const,smul_eq_mul,mul_one] at total
    rw [← Finset.sum_erase_add _ _ hx]
    have := Finset.card_erase_add_one hx
    have : loss G x ≤ 4 := Nat.sub_le _ _
    omega
  push Not at large
  have total := Finset.sum_le_sum (s := group G p) fun x hx =>
    ((short geo (mem_low.mp ((member ps).mp hx).1).1.1).2.2 (by have := large x hx; omega)).1
  rw [Finset.sum_const,smul_eq_mul] at total
  omega


end EndCount

end
end FourColor.Augment.Local.Straight.Surround
