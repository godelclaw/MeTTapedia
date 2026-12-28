import MettapediaFourColor.StraightPoleCrowdedGaps

/-!
# Each crowded heptagon without a neighbour of degree eight has two outlets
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

open GeometricWheelIndependentHats (seam)
open Fin.NatCast

open Port.Dual

variable (h : Guards R)

include geo h in
theorem large_gap (crowd : Crowded G a) (ab : G.Adj a b) (db : G.degree b ≠ 5) :
    7 ≤ G.degree b := by
  by_contra! small
  have five := geo.minimum_degree b
  have six : G.degree b = 6 := by omega
  obtain ⟨x,ax,bx,dx⟩ := another_gap geo h crowd.1 ab
  obtain ⟨d,rfl,rfl⟩ := expose (R := R) (n := 2) ax.symm
  have hub : G.degree d.fst = 2 + 5 := crowd.1
  obtain ⟨k,ek⟩ := WheelNeighborhood.covers R d geo.cyclic hub ab
  let j := -k
  let P := fun i : Index 2 => places R d i
  have eq : P j = b := by
    change petal R d (- -k) = b
    rw [neg_neg]
    exact ek
  have tail : j ≠ Arc.last 2 := fun e => bx (eq.symm.trans (congrArg P e))
  have rest (i : Index 2) (hi : i ≠ Arc.last 2) (ne : i ≠ j) : G.degree (P i) = 5 :=
    third_mark crowd ab (petal_adjacent R d _) (petal_adjacent R d _) bx
      (fun e => ne (neg_injective (petal_injective R d geo.cyclic hub (e.symm.trans eq.symm))))
      (fun e => hi (neg_injective (petal_injective R d geo.cyclic hub e.symm))) db dx
  have middle : j = 2 ∨ j = 3 := by
    by_contra! bad
    have test : ∀ t : Index 2, t ≠ Arc.last 2 → t ≠ 2 → t ≠ 3 →
        ∃ v : Index 2, ∀ i : Index 2, 1 ≤ i.val → i.val ≤ 4 →
          v+i ≠ Arc.last 2 ∧ v+i ≠ t := by decide
    obtain ⟨v,hv⟩ := test j tail bad.1 bad.2
    exact h.shut (four_window geo d hub v fun i l r =>
      rest _ (hv i l r).1 (hv i l r).2)
  have low : G.degree d.snd ≤ 6 :=
    (rest 0 (by decide) (by rcases middle with e|e <;> rw [e] <;> decide)).le.trans (by decide)
  exact h.closed d hub low (single_six j middle rest
    (show G.degree (P j) = 6 by rw [eq,six]))

def Sends (G : SimpleGraph W) [G.LocallyFinite] (a : W) :=
  Crowded G a ∧ ∀ b, G.Adj a b → G.degree b ≤ 7

include geo h in
theorem two_sevens (sender : Sends G a) :
    ∃ b c, b ≠ c ∧ G.Adj a b ∧ G.degree b = 7 ∧ G.Adj a c ∧ G.degree c = 7 := by
  have da := sender.1.1
  obtain ⟨x,ax⟩ := (degree_pos_iff_exists_adj (G := G) (v := a)).mp (by omega)
  obtain ⟨b,ab,_,db⟩ := another_gap geo h da ax
  obtain ⟨c,ac,ne,dc⟩ := another_gap geo h da ab
  exact ⟨b,c,ne,ab,le_antisymm (sender.2 _ ab) (large_gap geo h sender.1 ab db),
    ac,le_antisymm (sender.2 _ ac) (large_gap geo h sender.1 ac dc)⟩

end
end FourColor.Augment.Local.Straight.Surround
