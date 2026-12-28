import MettapediaFourColor.LocalPortTernaryRepair

/-!
# Two pairs of hexagons meeting a pentagon
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Tandem
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
open Ternary Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

/-- The two wings read the exterior in opposite directions from
position zero. The first hexagon sees three boundary sites and
the second sees two. The cap meets both hexagons. -/
def Wing (w : Word 10) (i : Fin 10) (a b t : Ink) :=
  a ≠ w 0 ∧ a ≠ w i ∧ a ≠ w (2*i) ∧
  b ≠ w (4*i) ∧ b ≠ w 5 ∧
  t ≠ w (2*i) ∧ t ≠ w (3*i) ∧ t ≠ w (4*i) ∧
  a ≠ b ∧ t ≠ a ∧ t ≠ b

/-- Only the inner hexagon colours b and c must disagree across
the join. A common centre colour p must work for both wings. -/
def Fill (w : Word 10) :=
  ∃ p a b t d c r, p ≠ w 0 ∧ b ≠ c ∧
    Wing w 1 a b t ∧ Wing w (-1) d c r ∧ p ≠ a ∧ p ≠ b ∧ p ≠ d ∧ p ≠ c

/-- Any field proper off the centre supplies the two wings. -/
def Start (w : Word 10) :=
  ∃ a b t d c r, b ≠ c ∧ Wing w 1 a b t ∧ Wing w (-1) d c r

def avoid (i : Fin 10) (x : Ink) := Ternary.away 9 (Ternary.mark i x)

def side (i : Fin 10) (a b : Ink) :=
  avoid 0 a &&& avoid i a &&& avoid (2*i) a &&&
  avoid (4*i) b &&& avoid 5 b &&&
  someOf (Parallel.next a b) fun t => avoid (2*i) t &&& avoid (3*i) t &&& avoid (4*i) t

def entries (i : Fin 10) (b : Ink) :=
  someOf (Parallel.next b b) fun a => side i a b

def allowed (i : Fin 10) (p b : Ink) :=
  someOf (Parallel.next p b) fun a => side i a b

def startMask := someOf palette fun b =>
  someOf (Parallel.next b b) fun c => entries 1 b &&& entries (-1) c

def fillMask := someOf palette fun p => avoid 0 p &&&
  someOf (Parallel.next p p) fun b =>
  someOf (Parallel.next p b) fun c => allowed 1 p b &&& allowed (-1) p c

variable {w : Word 10} (hw : Fixed.Anchored w) (ok : Proper w)
include hw ok

theorem read_avoid (i : Fin 10) (x : Ink) : Seen (avoid i x) w ↔ w i ≠ x :=
  (seen_away (k := 9) w _).trans (not_congr (seen_mark hw ok i x))

theorem read_side (i : Fin 10) (a b : Ink) (ab : a ≠ b) :
    Seen (side i a b) w ↔ ∃ t, Wing w i a b t := by
  simp only [side,seen_and,read_avoid hw ok,seen_some,Parallel.next,
    List.mem_filter,decide_eq_true_eq,contains,true_and,Wing]
  constructor
  · rintro ⟨⟨⟨⟨⟨x,y⟩,z⟩,u⟩,v⟩,t,⟨l,r⟩,⟨m,n⟩,o⟩
    exact ⟨t,x.symm,y.symm,z.symm,u.symm,v.symm,m.symm,n.symm,o.symm,ab,l,r⟩
  rintro ⟨t,x,y,z,u,v,m,n,o,_,l,r⟩
  exact ⟨⟨⟨⟨⟨x.symm,y.symm⟩,z.symm⟩,u.symm⟩,v.symm⟩,t,⟨l,r⟩,⟨m.symm,n.symm⟩,o.symm⟩

end
end FourColor.Augment.Local.Port.Wheel.Parallel.Tandem
