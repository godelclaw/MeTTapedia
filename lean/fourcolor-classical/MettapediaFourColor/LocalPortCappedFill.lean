import MettapediaFourColor.LocalPortTandemWing

/-!
# A pentagon surrounded by hexagons with a second pentagon across one side
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Capped
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
open Ternary Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

open Tandem (avoid read_avoid)

/-- The edge ab has pentagons p and q on its two sides.
The other side of the wheel around p is the path b,c,d,e,a. -/
def Fill (w : Word 10) :=
  ∃ p a b q c d e : Ink, a ≠ p ∧ b ≠ p ∧ b ≠ a ∧
    q ≠ a ∧ q ≠ b ∧ c ≠ p ∧ c ≠ b ∧ d ≠ p ∧ d ≠ c ∧ e ≠ p ∧ e ≠ d ∧ e ≠ a ∧
    a ≠ w 0 ∧ a ≠ w 1 ∧ q ≠ w 1 ∧ q ≠ w 2 ∧ q ≠ w 3 ∧ b ≠ w 3 ∧ b ≠ w 4 ∧
    c ≠ w 4 ∧ c ≠ w 5 ∧ c ≠ w 6 ∧ d ≠ w 6 ∧ d ≠ w 7 ∧ d ≠ w 8 ∧
    e ≠ w 8 ∧ e ≠ w 9 ∧ e ≠ w 0

def head (a b : Ink) :=
  avoid 0 a &&& avoid 1 a &&& avoid 3 b &&& avoid 4 b &&&
  someOf (Parallel.next a b) fun q => avoid 1 q &&& avoid 2 q &&& avoid 3 q

def tail (p a b : Ink) :=
  someOf (Parallel.next p b) fun c => avoid 4 c &&& avoid 5 c &&& avoid 6 c &&&
  someOf (Parallel.next p c) fun d => avoid 6 d &&& avoid 7 d &&& avoid 8 d &&&
  someOf ((Parallel.next p d).filter (· != a)) fun e => avoid 8 e &&& avoid 9 e &&& avoid 0 e

def fillMask :=
  someOf palette fun p =>
  someOf (Parallel.next p p) fun a =>
  someOf (Parallel.next p a) fun b => head a b &&& tail p a b

theorem fill_sound : Ternary.Sound (k := 9) Fill fillMask := by
  intro w hw ok h
  simp only [fillMask,head,tail,seen_some,seen_and,read_avoid hw ok,Parallel.next,
    List.mem_filter,decide_eq_true_eq,contains,true_and,bne_iff_ne] at h
  obtain ⟨p,a,⟨ap,_⟩,b,⟨bp,ba⟩,⟨⟨⟨⟨a0,a1⟩,b3⟩,b4⟩,q,⟨qa,qb⟩,⟨q1,q2⟩,q3⟩,
    c,⟨cp,cb⟩,⟨⟨c4,c5⟩,c6⟩,d,⟨dp,dc⟩,⟨⟨d6,d7⟩,d8⟩,
    e,⟨⟨ep,ed⟩,ea⟩,⟨e8,e9⟩,e0⟩ := h
  exact stop ⟨p,a,b,q,c,d,e,ap,bp,ba,qa,qb,cp,cb,dp,dc,ep,ed,ea,
    a0.symm,a1.symm,q1.symm,q2.symm,q3.symm,b3.symm,b4.symm,c4.symm,c5.symm,c6.symm,
    d6.symm,d7.symm,d8.symm,e8.symm,e9.symm,e0.symm⟩

end
end FourColor.Augment.Local.Port.Wheel.Parallel.Capped
