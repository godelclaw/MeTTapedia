import MettapediaFourColor.LocalPortBinaryDetour
import MettapediaFourColor.LocalPortExchangeStagger

/-!
# Any trapped class has a second edge labelling on the same ABCACB rim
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

variable [Finite W] {z : Fin 6 → W}

theorem Trapped.fresh (int : Contour.Integrates H) (s : Triangles H)
    (d : PlanarCuts H z) (ok : Vertex.Proper H p) (t : Trapped H z p)
    (h : Has H p X) (xy : Fits H X Y) (x : X ∘ z = west) (y : Y ∘ z = hinge) :
    Returns H z p (pair X Y) := by
  have hy := h.next ok xy
  rcases (hy.tight ok t).depart d y ⟨_,xy.symm,x⟩ with ⟨A,ya,a⟩ | ⟨B,yb,b⟩
  · have ha := hy.next ok ya
    rcases (ha.tight ok t).fork d a ⟨_,ya.symm,y⟩ with w | u
    · refine t.westward d ok ha a w (split_short s d xy ya y a (i := 0)
        ?_ (by decide +kernel) (by decide +kernel))
      exact (show (X ∘ z) 0 ≠ (X ∘ z) (0+1) by rw [x]; decide +kernel)
    · refine t.eastward d ok ha a u (split_short s d xy.third.2 ya y a (i := 3)
        ?_ (by decide +kernel) (by decide +kernel))
      have e : (X + Y) ∘ z = east := by
        rw [← sum_west,← x,← y]
        rfl
      exact (show ((X + Y) ∘ z) 3 ≠ ((X + Y) ∘ z) (3+1) by rw [e]; decide +kernel)
  obtain ⟨C,D,A,bc,cd,da,c,v,a,ha,w⟩ := t.detour d ok hy yb y b
  exact t.westward d ok ha a w (split_long int d xy yb bc cd da x y b c v a)

open Exchange.Star.Double

theorem Trapped.start (d : PlanarCuts H z) (ok : Vertex.Proper H p)
    (t : Trapped H z p) :
    ∃ X Y, Has H p X ∧ Fits H X Y ∧ X ∘ z = west ∧ Y ∘ z = hinge := by
  obtain ⟨q,g,c⟩ := stagger d.divides ok d.rim t
  let Y := bit (ink 3) ∘ q
  let B := bit (ink 2) ∘ q
  have hy : Has H p Y := ⟨q,ink 3,g,by decide +kernel,rfl⟩
  have yb : Fits H Y B :=
    read (Vertex.route_proper ok g) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y : Y ∘ z = hinge := by
    change bit (ink 3) ∘ (q ∘ z) = hinge
    rw [c]; decide +kernel
  have b : B ∘ z = mid := by
    change bit (ink 2) ∘ (q ∘ z) = mid
    rw [c]; decide +kernel
  obtain ⟨_,_,A,_,_,_,_,_,a,h,⟨X,f,x⟩⟩ := t.detour d ok hy yb y b
  have hx := h.next ok f
  obtain ⟨V,l,v⟩ := (hx.tight ok t).westStep d x ⟨_,f.symm,a⟩
  exact ⟨X,V,hx,l,x,v⟩

theorem Trapped.twice (int : Contour.Integrates H) (s : Triangles H)
    (d : PlanarCuts H z) (ok : Vertex.Proper H p) (t : Trapped H z p) :
    ∃ q r, Vertex.Route H p q ∧ Vertex.Route H p r ∧
      q ∘ z = pair west hinge ∧ r ∘ z = pair west hinge ∧ Different H q r := by
  obtain ⟨X,Y,h,f,x,y⟩ := t.start d ok
  obtain ⟨r,g,v,k⟩ := t.fresh int s d ok h f x y
  refine ⟨_,r,h.move ok f,g,?_,v,k⟩
  rw [← x,← y]; rfl

end
end FourColor.Augment.Local.Port.Vertex.Binary
