import MettapediaFourColor.LocalPortReflectionCount
import MettapediaFourColor.LocalPortFloodOrigin
import MettapediaFourColor.LocalPortReverse
import MettapediaFourColor.LocalPortTripleExit

/-!
# A six-six edge with pentagons on both sides
-/
namespace FourColor.Augment.Local.Port.Dual.Moment
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Diamond

open Fin.NatCast
abbrev Rim := Word 8

/-- The rim in order is u c d s r q a b. The inner edge t,h
has ends facing u and r. The pentagons x,y face a and d. -/
abbrev avoid (p i j k : Ink) := p ≠ i ∧ p ≠ j ∧ p ≠ k
abbrev Allows (w : Rim) (t h x y : Ink) :=
  avoid t (w 7) (w 0) (w 1) ∧ avoid h (w 3) (w 4) (w 5) ∧
  avoid x (w 5) (w 6) (w 7) ∧ avoid y (w 1) (w 2) (w 3) ∧
  t ≠ h ∧ x ≠ t ∧ x ≠ h ∧ y ≠ t ∧ y ≠ h

abbrev Fill (w : Rim) :=
  ∃ t : Ink, avoid t (w 7) (w 0) (w 1) ∧
    ∃ h : Ink, t ≠ h ∧ avoid h (w 3) (w 4) (w 5) ∧
      (∃ x : Ink, x ≠ t ∧ x ≠ h ∧ avoid x (w 5) (w 6) (w 7)) ∧
      (∃ y : Ink, y ≠ t ∧ y ≠ h ∧ avoid y (w 1) (w 2) (w 3))

theorem fill_iff {w : Rim} : Fill w ↔ ∃ t h x y, Allows w t h x y := by
  constructor
  · rintro ⟨t,a,h,th,b,⟨x,xt,xh,c⟩,y,yt,yh,d⟩
    exact ⟨t,h,x,y,a,b,c,d,th,xt,xh,yt,yh⟩
  rintro ⟨t,h,x,y,a,b,c,d,th,xt,xh,yt,yh⟩
  exact ⟨t,a,h,th,b,⟨x,xt,xh,c⟩,y,yt,yh,d⟩

abbrev perm (s : Fin 4) (i : Fin 8) :=
  match s with
  | 0 => i
  | 1 => -i
  | 2 => i+4
  | 3 => -i+4

theorem form (s t : Fin 4) : ∃ r : Fin 4, ∀ i, perm s (perm t i) = perm r i :=
  (show ∀ s t : Fin 4, ∃ r : Fin 4, ∀ i, perm s (perm t i) = perm r i
    by decide +kernel) s t

theorem unturn {w : Rim} (s : Fin 4) (h : Fill (w ∘ perm s)) : Fill w := by
  obtain ⟨t,r,x,y,ht,hr,hx,hy,a,b,c,d,e⟩ := fill_iff.mp h
  have rev {z i j k : Ink} (ok : avoid z i j k) : avoid z k j i :=
    ⟨ok.2.2,ok.2.1,ok.1⟩
  apply fill_iff.mpr
  fin_cases s
  · exact ⟨t,r,x,y,ht,hr,hx,hy,a,b,c,d,e⟩
  · exact ⟨t,r,y,x,rev ht,rev hr,rev hy,rev hx,a,d,e,b,c⟩
  · exact ⟨r,t,y,x,hr,ht,hy,hx,a.symm,e,d,c,b⟩
  · exact ⟨r,t,x,y,rev hr,rev ht,rev hx,rev hy,a.symm,c,b,e,d⟩

variable {W : Type} {H : SimpleGraph W} {z : Fin 8 → W}
  {p q : W → Ink} {S : Finset (W → Ink)} {w : Rim}

theorem order (disk : Divides H z) (s : Fin 4) : Divides H (z ∘ perm s) := by
  fin_cases s
  · exact disk
  · exact PlanarCuts.reverse_divides disk
  · exact Port.Height.Flood.shift_divides disk 4
  · exact PlanarCuts.reverse_divides (Port.Height.Flood.shift_divides disk 4)

def Seen (S : Finset (W → Ink)) (z : Fin 8 → W) (w : Rim) :=
  ∃ p ∈ S, ∃ s, p ∘ z ∘ perm s = w

theorem original (hp : p ∈ S) : Seen S z (p ∘ z) := ⟨p,hp,0,rfl⟩

theorem turn (a : Seen S z w) (t : Fin 4) : Seen S z (w ∘ perm t) := by
  obtain ⟨p,hp,s,rfl⟩ := a
  obtain ⟨r,e⟩ := form s t
  exact ⟨p,hp,r,funext fun i => by simp only [Function.comp_apply,e]⟩

theorem blocked (no : ∀ p ∈ S, ¬Fill (p ∘ z)) (a : Seen S z w) : ¬Fill w := by
  obtain ⟨p,hp,s,rfl⟩ := a
  exact fun f => no p hp (unturn s f)

theorem keep (cl : Closed H S) (hp : p ∈ S) (r : Vertex.Route H p q) : q ∈ S := by
  induction r with
  | refl => exact hp
  | tail _ e ih => exact cl.step _ ih _ e

variable [Finite W]

theorem name (cl : Closed H S) (a : Seen S z w) (x y : Ink) :
    Seen S z (fix x y ∘ w) := by
  obtain ⟨p,hp,s,rfl⟩ := a
  have r : Vertex.Route H p (fix x y ∘ p) := Crown.paint (cl.good p hp) (y+x+(0,1)) x
  exact ⟨_,keep cl hp r,s,rfl⟩

end Diamond

end
end FourColor.Augment.Local.Port.Dual.Moment
