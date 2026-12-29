import MettapediaFourColor.LocalPortFreezeSphere

/-!
# Alternating rows with independent column switches
-/
namespace FourColor.Augment.Local.Port.Vertex.Freeze
open SimpleGraph Relation Equiv Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Circle
variable {I : Type} {c : Circle I} {h : ℕ}
open Node
local notation "V" => Node c h

/-- The two columns of a sector use disjoint pairs, on both parities
of the level. The second column can be switched as a whole. -/
def light (s t : Bool) : Ink :=
  if s then (if t then (1,1) else (1,0)) else (if t then (1,0) else (0,1))

def change (s : Bool) : Ink := if s then (0,1) else (1,1)

def shade (s t bit on : Bool) : Ink :=
  if bit then (if t = on then 0 else change s) else light s t

def endInk (settled : Bool) : Ink := if settled then 0 else (1,1)

def parity (n : ℕ) : Bool := n % 2 == 1

@[simp] theorem parity_zero : parity 0 = false := rfl
@[simp] theorem parity_succ (n : ℕ) : parity (n + 1) = !(parity n) := by
  apply Bool.eq_iff_iff.mpr
  simp [parity]
  omega

theorem sides : ∀ s t b a d, shade s t b a ≠ shade s t (!b) d := by decide +kernel
theorem upright : ∀ s t b a, shade s t b a ≠ shade s (!t) b a := by decide +kernel
theorem changes : ∀ s t b, shade s t b false ≠ shade s t b true ↔ b = true := by
  decide +kernel
theorem covers : ∀ s t b : Bool, ∀ k : Ink, k ≠ shade s t b false →
    k = shade s t (!b) false ∨ k = shade s (!t) b false ∨ k = shade s (!t) (!b) false := by
  decide +kernel
theorem reaches_tip : ∀ s t, shade s t true false + change s = shade s t true true ∧
    shade s t true false + shade s (!t) true false = change s := by decide +kernel

/-- Each column may be switched only in a marked sector. On the first
side switching the column also settles the centre. On the other side
the centre can wait. -/
structure Plan (c : Circle I) where
  swap : Bool → I → Bool
  lift : I → Bool
  selected : ∀ s i, swap s i = true → i ∈ c.marked
  ready : ∀ i, lift i = true → swap true i = true

namespace Plan
variable (a : Plan c)

def settled (s : Bool) (i : I) := if s then a.lift i else a.swap false i

def paint (h : ℕ) : Node c h → Ink
  | pole s => light s (!(parity h))
  | centre s i _ => endInk (a.settled s i)
  | ring s j v => shade s (parity j.val) v.2 (a.swap s v.1)

theorem inactive (s : Bool) {i : I} (e : i ∉ c.marked) : a.swap s i = false := by
  by_contra n
  exact e (a.selected s i (by simp_all))

@[simp] theorem high (s : Bool) (i : I) : a.paint h (top s i) = light s false := rfl

theorem tip_clear (s : Bool) {i : I} (e : i ∉ c.marked) :
    a.paint h (tip s i) = 0 := by
  unfold tip
  simp [paint,a.inactive s e,shade]

theorem neighbours (s : Bool) (i : I) :
    endInk (a.settled s i) ≠ a.paint h (tip s i) ∧
    endInk (a.settled s i) ≠ light s false ∧
    endInk (a.settled s i) ≠ light (!s) false := by
  exact (show ∀ s l b d : Bool, (l = true → d = true) →
    endInk (if s then l else b) ≠ shade s false true (if s then d else b) ∧
    endInk (if s then l else b) ≠ light s false ∧
    endInk (if s then l else b) ≠ light (!s) false by decide +kernel)
    s (a.lift i) (a.swap false i) (a.swap true i) (a.ready i) |>.imp_left (by
      intro r
      cases s <;> exact r)

end Plan

end Circle

end
end FourColor.Augment.Local.Port.Vertex.Freeze
