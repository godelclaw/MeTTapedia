import MettapediaFourColor.HexTurnConvergence
import MettapediaFourColor.HexTurnTriple

/-!
# The two shapes forced by a triangle of changes
-/
namespace FourColor.HexTurn
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open FourColor.Augment.Local.Port.Wheel.Parallel
open FourColor.Augment.Local.Port.Dual.Moment
open FourColor.Augment.Local.Port.Dual
open Fin.NatCast
variable {V : Type} {G : SimpleGraph V} {R : Data G}
  {l r p q : V → F2} {x y u v : V} {z : Fin 5 → V} {c : F2}

variable [G.LocallyFinite]

/-- A diamond of changed sites with two gaps on one pair of
opposite vertices and two overlaps on the other. The central edge
may run either way. -/
def DoubleAt (G : SimpleGraph V) [G.LocallyFinite] (l r : V → F2) (x : V) :=
  6 ≤ G.degree x ∧ OverlapAt l r x ∧
  ∃ y u v, OverlapAt l r y ∧ Gap l r u ∧ Gap l r v ∧ x ≠ y ∧ u ≠ v ∧
    G.Adj x u ∧ G.Adj x v ∧ G.Adj y u ∧ G.Adj y v ∧ (G.Adj x y ∨ G.Adj u v)

variable [Finite V] (geo : WheelGeometricDomain.Data R)
  (s : WeakField G l) (t : WeakField G r) (low : PentagonalGaps G l r)
  (clear : ∀ i, ¬ DoubleAt G l r i)
include geo s t low clear

theorem twins_from_edge (dx : Mark l r x) (dy : Mark l r y) (a : G.Adj x y)
    (same : r x = r y) : Plate.Twins G x := by
  obtain ⟨k,q⟩ : ∃ k, G.degree x = k + 5 := ⟨_,(Nat.sub_add_cancel (geo.minimum_degree x)).symm⟩
  obtain ⟨z,o,rfl⟩ := RimAt.around geo q a
  have b : G.Adj (z 0) (z 1) := by simpa only [zero_add] using o.edge geo.triangular 0
  have c : G.Adj (z 0) (z (-1)) := by
    simpa only [neg_add_cancel] using (o.edge geo.triangular (-1)).symm
  have sep : z 1 ≠ z (-1) := by
    apply o.dist.ne
    intro e
    have d : 1 + 1 = (0 : Fin (k+5)) :=
      (congrArg (· + 1) e).trans (neg_add_cancel _)
    have w := congrArg Fin.val d
    rw [Fin.val_add,Fin.val_one,Fin.val_zero,Nat.mod_eq_of_lt (by omega)] at w
    omega
  have bu := o.spoke 1
  have cu := o.spoke (-1)
  have db := third_marks s t dx dy a b bu same
  have dc := third_marks s t dx dy a c cu same
  have nb : r (z 0) ≠ r (z 1) := t a b bu.symm same
  have nc : r (z 0) ≠ r (z (-1)) := t a c cu.symm same
  have atFive ⦃i⦄ (e : 6 ≤ G.degree i → DoubleAt G l r i) : G.degree i = 5 := by
    have minimum := geo.minimum_degree i
    by_contra v
    exact clear i (e (by omega))
  have finish (cx : G.degree x = 5) (cy : G.degree (z 0) = 5)
      (cu' : G.degree (z 1) = 5) (cv : G.degree (z (-1)) = 5) : Plate.Twins G x :=
    ⟨cx,z 0,z 1,z (-1),a,bu,cu,b,c,sep,cy,cu',cv⟩
  by_cases h : r (z 0) = 0
  · have e : r (z 0) ≠ 1 := fun j => zero_ne_one (h.symm.trans j)
    have m : OverlapAt l r (z 1) := ⟨db,common_bit nb e⟩
    have n : OverlapAt l r (z (-1)) := ⟨dc,common_bit nc e⟩
    refine finish (low dx (same.trans h)) (low dy h) ?_ ?_
    · exact atFive fun d => ⟨d,m,_,x,z 0,n,⟨dx,same.trans h⟩,⟨dy,h⟩,
        sep,a.ne,bu.symm,b.symm,cu.symm,c.symm,.inr a⟩
    exact atFive fun d => ⟨d,n,_,x,z 0,m,⟨dx,same.trans h⟩,⟨dy,h⟩,
      sep.symm,a.ne,cu.symm,c.symm,bu.symm,b.symm,.inr a⟩
  have g1 : Gap l r (z 1) := ⟨db,common_bit nb h⟩
  have g2 : Gap l r (z (-1)) := ⟨dc,common_bit nc h⟩
  have e : r (z 0) = 1 := common_bit (Ne.symm h) zero_ne_one
  refine finish ?_ ?_ (low db g1.2) (low dc g2.2)
  · exact atFive fun d => ⟨d,⟨dx,same.trans e⟩,z 0,_,_,⟨dy,e⟩,g1,g2,
      a.ne,sep,bu,cu,b,c,.inl a⟩
  exact atFive fun d => ⟨d,⟨dy,e⟩,x,_,_,⟨dx,same.trans e⟩,g1,g2,
    a.ne.symm,sep,b,c,bu,cu,.inl a.symm⟩

theorem web_of_clear (no : ∀ i, ¬ Plate.Twins G i) : Web G l r := by
  refine ⟨s,t,?_⟩
  intro i j k di dj dk a b c
  have neq ⦃u v⦄ (p : Mark l r u) (q : Mark l r v) (e : G.Adj u v) : r u ≠ r v :=
    fun z => no _ (twins_from_edge geo s t low clear p q e z)
  exact neq dj dk b (common_bit (neq di dj a) (neq di dk c.symm))

end
end FourColor.HexTurn
