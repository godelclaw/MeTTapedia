import MettapediaFourColor.LocalPortBinarySeparation

/-!
# The interior labels along a forced detour
-/
namespace FourColor.Augment.Local.Port.Vertex.Binary
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Port.Dual Dual.Moment RimWord
open Crown (ink)
open Wheel.Parallel.Ternary.ThreeFives.Diameter
open Chamber.Layer Cube
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {r : W → Ink}
  {X Y Z : W → F2} {a b c : Ink} {n : ℕ}

variable [Finite W] {z : Fin 6 → W} {A B C D : W → F2}

/-- A detour from the middle word to the alternating word. The old
columns stay available for the test of whether the detour can close. -/
theorem Trapped.detour (d : PlanarCuts H z) (ok : Vertex.Proper H p)
    (t : Trapped H z p) (h : Has H p Y) (yb : Fits H Y B)
    (y : Y ∘ z = hinge) (b : B ∘ z = mid) :
    ∃ C D A, Fits H B C ∧ Fits H C D ∧ Fits H D A ∧
      C ∘ z = low ∧ D ∘ z = high ∧ A ∘ z = alt ∧ Has H p A ∧ Offer H z A west := by
  have hb := h.next ok yb
  obtain ⟨C,bc,c⟩ := (hb.tight ok t).midStep d b ⟨_,yb.symm,y⟩
  have hc := hb.next ok bc
  obtain ⟨D,cd,v⟩ := (hc.tight ok t).lowStep d c ⟨_,bc.symm,b⟩
  have hd := hc.next ok cd
  obtain ⟨A,da,a⟩ := (hd.tight ok t).highStep d v ⟨_,cd.symm,c⟩
  have ha := hd.next ok da
  exact ⟨C,D,A,bc,cd,da,c,v,a,ha,(ha.tight ok t).altStep d a ⟨_,da.symm,v⟩⟩

def Returns (H : SimpleGraph W) (z : Fin 6 → W) (p q : W → Ink) :=
  ∃ r, Vertex.Route H p r ∧ r ∘ z = pair west hinge ∧ Different H q r

theorem Trapped.westward (d : PlanarCuts H z) (ok : Vertex.Proper H p)
    (t : Trapped H z p) (ha : Has H p A) (a : A ∘ z = alt) (w : Offer H z A west)
    (n : ¬Fits H A X) : Returns H z p (pair X Y) := by
  obtain ⟨X',ax,x⟩ := w
  have hx := ha.next ok ax
  obtain ⟨Y',xy,y⟩ := (hx.tight ok t).westStep d x ⟨_,ax.symm,a⟩
  refine ⟨_,hx.move ok xy,?_,different_first n ax⟩
  rw [← x,← y]
  rfl

theorem Trapped.eastward (d : PlanarCuts H z) (ok : Vertex.Proper H p)
    (t : Trapped H z p) (ha : Has H p A) (a : A ∘ z = alt) (w : Offer H z A east)
    (n : ¬Fits H A (X + Y)) : Returns H z p (pair X Y) := by
  obtain ⟨U,au,u⟩ := w
  have hu := ha.next ok au
  obtain ⟨Y',uy,y⟩ := (hu.tight ok t).eastStep d u ⟨_,au.symm,a⟩
  have f := uy.third.2
  have h := (hu.next ok uy).next ok f.symm
  refine ⟨_,h.move ok f,?_,different_sum n ?_⟩
  · rw [← sum_east,← u,← y]
    rfl
  · rw [add_assoc,show Y' + Y' = 0 by
      funext i; exact (show ∀ x : F2, x+x = 0 by decide +kernel) _,add_zero]
    exact au

end
end FourColor.Augment.Local.Port.Vertex.Binary
