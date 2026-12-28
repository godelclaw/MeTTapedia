import MettapediaFourColor.LocalPortTandemWing

/-!
# One transfer rule for two ends of a triangle strip
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.BentStrip
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
open Ternary Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

/-- The state after triangles pxz, xzy, zyt and yts is the ordered
pair (t,s). The continuation can inspect both colours at once. -/
def Prefix {k : ℕ} (w : Word (k+1)) (l : Fin (k+1))
    (endTest : Ink → Ink → Prop) : Prop :=
  ∃ p x z y t s : Ink,
    x ≠ p ∧ z ≠ p ∧ z ≠ x ∧ y ≠ x ∧ y ≠ z ∧ t ≠ z ∧ t ≠ y ∧ s ≠ y ∧ s ≠ t ∧
    p ≠ w 0 ∧ p ≠ w 1 ∧ p ≠ w 2 ∧ x ≠ w (l+1) ∧ x ≠ w (l+2) ∧ x ≠ w 0 ∧
    z ≠ w 2 ∧ z ≠ w 3 ∧ y ≠ w l ∧ y ≠ w (l+1) ∧ t ≠ w 3 ∧
    s ≠ w (l-2) ∧ s ≠ w (l-1) ∧ s ≠ w l ∧ endTest t s

def skipSite (k : ℕ) [NeZero k] (i : Fin (k+1)) (x : Ink) := Ternary.away k (Ternary.mark i x)

def test (k : ℕ) [NeZero k] (l : Fin (k+1)) (after : Ink → Ink → ℕ) :=
  let no := skipSite k
  someOf palette fun p => no 0 p &&& no 1 p &&& no 2 p &&&
  someOf (Parallel.next p p) fun x => no (l+1) x &&& no (l+2) x &&& no 0 x &&&
  someOf (Parallel.next p x) fun z => no 2 z &&& no 3 z &&&
  someOf (Parallel.next x z) fun y => no l y &&& no (l+1) y &&&
  someOf (Parallel.next z y) fun t => no 3 t &&&
  someOf (Parallel.next y t) fun s => no (l-2) s &&& no (l-1) s &&& no l s &&& after t s

variable {k : ℕ} [NeZero k] {w : Word (k+1)} (hw : Fixed.Anchored w) (ok : Proper w)
include hw ok

theorem read_skip (i : Fin (k+1)) (x : Ink) : Seen (skipSite k i x) w ↔ w i ≠ x :=
  (seen_away (k := k) w _).trans (not_congr (seen_mark hw ok i x))

theorem transfer (l : Fin (k+1)) {after : Ink → Ink → ℕ} {finish : Ink → Ink → Prop}
    (tail : ∀ t s, Seen (after t s) w → finish t s)
    (h : Seen (test k l after) w) : Prefix w l finish := by
  simp only [test,seen_some,seen_and,read_skip hw ok,Parallel.next,
    List.mem_filter,decide_eq_true_eq,contains,true_and] at h
  obtain ⟨p,⟨⟨p0,p1⟩,p2⟩,x,⟨xp,_⟩,⟨⟨x1,x2⟩,x0⟩,z,⟨zp,zx⟩,⟨z2,z3⟩,
    y,⟨yx,yz⟩,⟨y0,y1⟩,t,⟨tz,ty⟩,t3,s,⟨sy,st⟩,⟨⟨s2,s1⟩,s0⟩,hs⟩ := h
  exact ⟨p,x,z,y,t,s,xp,zp,zx,yx,yz,tz,ty,sy,st,p0.symm,p1.symm,p2.symm,
    x1.symm,x2.symm,x0.symm,z2.symm,z3.symm,y0.symm,y1.symm,t3.symm,
    s2.symm,s1.symm,s0.symm,tail _ _ hs⟩

end
end FourColor.Augment.Local.Port.Wheel.Parallel.BentStrip
