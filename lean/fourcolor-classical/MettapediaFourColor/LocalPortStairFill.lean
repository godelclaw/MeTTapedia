import MettapediaFourColor.LocalPortTandemWing

/-!
# A strip between two bare pentagons
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Stair
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
open Ternary Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

open Tandem (avoid read_avoid)

/-- The four triangles are pxz, xzy, zyt, ytq.
For each step remember the colours at the last two sites. -/
def Fill (w : Word 10) :=
  ∃ p x z y t q : Ink, x ≠ p ∧ z ≠ p ∧ z ≠ x ∧ y ≠ x ∧ y ≠ z ∧
    t ≠ z ∧ t ≠ y ∧ q ≠ y ∧ q ≠ t ∧
    p ≠ w 0 ∧ p ≠ w 1 ∧ p ≠ w 2 ∧ x ≠ w 8 ∧ x ≠ w 9 ∧ x ≠ w 0 ∧ z ≠ w 2 ∧ z ≠ w 3 ∧
    y ≠ w 7 ∧ y ≠ w 8 ∧ t ≠ w 3 ∧ t ≠ w 4 ∧ t ≠ w 5 ∧ q ≠ w 5 ∧ q ≠ w 6 ∧ q ≠ w 7

def fillMask :=
  someOf palette fun p => avoid 0 p &&& avoid 1 p &&& avoid 2 p &&&
  someOf (Parallel.next p p) fun x => avoid 8 x &&& avoid 9 x &&& avoid 0 x &&&
  someOf (Parallel.next p x) fun z => avoid 2 z &&& avoid 3 z &&&
  someOf (Parallel.next x z) fun y => avoid 7 y &&& avoid 8 y &&&
  someOf (Parallel.next z y) fun t => avoid 3 t &&& avoid 4 t &&& avoid 5 t &&&
  someOf (Parallel.next y t) fun q => avoid 5 q &&& avoid 6 q &&& avoid 7 q

theorem fill_sound : Ternary.Sound (k := 9) Fill fillMask := by
  intro w hw ok h
  simp only [fillMask,seen_some,seen_and,read_avoid hw ok,Parallel.next,
    List.mem_filter,decide_eq_true_eq,contains,true_and] at h
  obtain ⟨p,⟨⟨p0,p1⟩,p2⟩,x,⟨xp,_⟩,⟨⟨x8,x9⟩,x0⟩,z,⟨zp,zx⟩,⟨z2,z3⟩,
    y,⟨yx,yz⟩,⟨y7,y8⟩,t,⟨tz,ty⟩,⟨⟨t3,t4⟩,t5⟩,q,⟨qy,qt⟩,⟨q5,q6⟩,q7⟩ := h
  exact stop ⟨p,x,z,y,t,q,xp,zp,zx,yx,yz,tz,ty,qy,qt,p0.symm,p1.symm,p2.symm,
    x8.symm,x9.symm,x0.symm,z2.symm,z3.symm,y7.symm,y8.symm,t3.symm,t4.symm,t5.symm,
    q5.symm,q6.symm,q7.symm⟩

end
end FourColor.Augment.Local.Port.Wheel.Parallel.Stair
