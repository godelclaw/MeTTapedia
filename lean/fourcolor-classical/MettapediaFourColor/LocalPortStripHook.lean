import MettapediaFourColor.LocalPortStripTransfer

/-!
# A strip of five triangles turning back at the fourth vertex
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.BentStrip.Hook
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
open Ternary Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

/-- The state after pzy, zyt, yts is the ordered pair t,s.
Both of the last triangles keep t. -/
def Fill (w : Word 11) :=
  ∃ p z y t s r e : Ink,
    z ≠ p ∧ y ≠ p ∧ y ≠ z ∧ t ≠ z ∧ t ≠ y ∧ s ≠ y ∧ s ≠ t ∧
    r ≠ t ∧ r ≠ s ∧ e ≠ t ∧ e ≠ r ∧
    p ≠ w 0 ∧ p ≠ w 1 ∧ p ≠ w 2 ∧ z ≠ w 2 ∧ z ≠ w 3 ∧ z ≠ w 4 ∧
    y ≠ w 10 ∧ y ≠ w 0 ∧ t ≠ w 4 ∧ s ≠ w 8 ∧ s ≠ w 9 ∧ s ≠ w 10 ∧
    r ≠ w 6 ∧ r ≠ w 7 ∧ r ≠ w 8 ∧ e ≠ w 4 ∧ e ≠ w 5 ∧ e ≠ w 6

def cap (t s : Ink) :=
  let no := skipSite 10
  someOf (Parallel.next t s) fun r => no 6 r &&& no 7 r &&& no 8 r &&&
  someOf (Parallel.next t r) fun e => no 4 e &&& no 5 e &&& no 6 e

def fillMask :=
  let no := skipSite 10
  someOf palette fun p => no 0 p &&& no 1 p &&& no 2 p &&&
  someOf (Parallel.next p p) fun z => no 2 z &&& no 3 z &&& no 4 z &&&
  someOf (Parallel.next p z) fun y => no 10 y &&& no 0 y &&&
  someOf (Parallel.next z y) fun t => no 4 t &&&
  someOf (Parallel.next y t) fun s => no 8 s &&& no 9 s &&& no 10 s &&& cap t s

theorem fill_sound : Ternary.Sound (k := 10) Fill fillMask := by
  intro w hw ok h
  apply stop
  simp only [fillMask,cap,seen_some,seen_and,read_skip hw ok,Parallel.next,
    List.mem_filter,decide_eq_true_eq,contains,true_and] at h
  obtain ⟨p,⟨⟨p0,p1⟩,p2⟩,z,⟨zp,_⟩,⟨⟨z2,z3⟩,z4⟩,
    y,⟨yp,yz⟩,⟨y10,y0⟩,t,⟨tz,ty⟩,t4,s,⟨sy,st⟩,⟨⟨s8,s9⟩,s10⟩,
    r,⟨rt,rs⟩,⟨⟨r6,r7⟩,r8⟩,e,⟨et,er⟩,⟨e4,e5⟩,e6⟩ := h
  exact ⟨p,z,y,t,s,r,e,zp,yp,yz,tz,ty,sy,st,rt,rs,et,er,p0.symm,p1.symm,p2.symm,
    z2.symm,z3.symm,z4.symm,y10.symm,y0.symm,t4.symm,s8.symm,s9.symm,s10.symm,
    r6.symm,r7.symm,r8.symm,e4.symm,e5.symm,e6.symm⟩

end
end FourColor.Augment.Local.Port.Wheel.Parallel.BentStrip.Hook
