import MettapediaFourColor.LocalHelixSupply

/-! # Six independent colours at the ends of unequal rails

The interior uses one cyclic word. The six pins have independent lists.
All incidences of a fan inspect the very same word, even if its period
is shorter than a rail. Existence of these inputs for the unequal case
is a separate finite computation plus insertion argument. -/
namespace FourColor.Augment.Local.Helix
open SimpleGraph
set_option backward.isDefEq.respectTransparency false
variable {n d l r s : ℕ}

namespace Unequal

structure Layout where
  len : Arm → ℕ
  lead : Arm → ℕ
  space : ∀ a, 2 ≤ lead a
  room : ∀ a, lead a + 2 ≤ len a
  exit : ∀ a, len a + 2 ≤ len (succ a) + lead a

variable (L : Layout)

abbrev Site := (a : Arm) × Fin (L.len a + 1)

def edge (u v : Site L) : Prop :=
  (u.1 = v.1 ∧ u.2.val + 1 = v.2.val) ∨
    (v.1 = succ u.1 ∧ Contact (L.len u.1) (L.lead u.1) u.2.val v.2.val)

def net := SimpleGraph.fromRel (edge L)

/-- The three views of the word agree after shifting the origin. -/
structure Tape where
  v : Arm → ℕ → Colour
  shift : ∀ a x, v (succ a) x = v a (x + 2 * L.lead a + 1)
  near : ∀ a x, v a x ≠ v a (x+1)
  far : ∀ a x, v a x ≠ v a (x+2)
  north : Arm → Colour
  south : Arm → Colour
  top : ∀ a, north a ≠ north (succ a)
  bot : ∀ a, south a ≠ south (succ a)
  first : ∀ a, north a ≠ v a 2
  last : ∀ a, v a (2*(L.len a - 1)) ≠ south a
  head : ∀ a i, 0 < i → i ≤ L.lead a + 1 → v a (2*i) ≠ north (succ a)
  foot : ∀ a j, L.len a ≤ j + L.lead a + 1 → j < L.len (succ a) →
    south a ≠ v (succ a) (2*j)

namespace Tape
variable {L} (t : Tape L)

def atRow (a : Arm) (i : ℕ) :=
  if i = 0 then t.north a else if i = L.len a then t.south a else t.v a (2*i)

theorem side (a : Arm) (i : ℕ) (h : i < L.len a) :
    t.atRow a i ≠ t.atRow a (i+1) := by
  have := L.room a
  by_cases z : i = 0
  · subst i
    simpa [atRow, show 1 ≠ L.len a by omega] using t.first a
  by_cases e : i+1 = L.len a
  · simp only [atRow, ite_eq_right z, ite_eq_right h.ne,
      ite_eq_right (Nat.succ_ne_zero i), ite_eq_left e]
    rw [show i = L.len a - 1 by omega]
    exact t.last a
  simpa [atRow, z, h.ne, e, Nat.mul_add] using t.far a (2*i)

theorem across (a : Arm) (i j : ℕ) (hi : i ≤ L.len a) (hj : j ≤ L.len (succ a))
    (p : Contact (L.len a) (L.lead a) i j) :
    t.atRow a i ≠ t.atRow (succ a) j := by
  have := L.room a
  have := L.exit a
  have := L.space a
  unfold Contact at p
  by_cases z : j = 0
  · by_cases s : i = 0
    · simpa [atRow,s,z] using t.top a
    simpa [atRow,s,z,show i ≠ L.len a by omega] using t.head a i (by omega) (by omega)
  have f : i ≠ 0 := by omega
  by_cases e : i = L.len a
  · by_cases w : j = L.len (succ a)
    · simpa only [atRow,ite_eq_right z,ite_eq_right f,ite_eq_left e,ite_eq_left w] using t.bot a
    simpa only [atRow,ite_eq_right z,ite_eq_right f,ite_eq_left e,ite_eq_right w] using
      t.foot a j (by omega) (by omega)
  have w : j ≠ L.len (succ a) := by omega
  simp only [atRow,ite_eq_right z,ite_eq_right f,ite_eq_right e,ite_eq_right w,t.shift]
  rcases show i = j + L.lead a ∨ i = j + L.lead a + 1 by omega with q|q
  · rw [show 2*j + 2*L.lead a + 1 = 2*i + 1 by omega]
    exact t.near a _
  rw [show 2*i = 2*j + 2*L.lead a + 1 + 1 by omega]
  exact (t.near a _).symm

def paint (u : Site L) := t.atRow u.1 u.2.val

theorem proper {u v : Site L} (h : edge L u v) : t.paint u ≠ t.paint v := by
  unfold paint
  unfold edge at h
  have ui := u.2.isLt
  have vi := v.2.isLt
  generalize u.2.val = i at *
  generalize v.2.val = j at *
  rcases h with ⟨e,g⟩|⟨e,g⟩
  · have el := congrArg L.len e
    rw [← e,← g]
    exact t.side _ _ (by omega)
  have el := congrArg L.len e
  rw [e]
  apply t.across _ _ _ (by omega) _ g
  omega

def solution : (net L).Coloring Colour :=
  SimpleGraph.Coloring.mk t.paint fun h =>
    ((fromRel_adj _ _ _).mp h).2.elim t.proper (fun p => (t.proper p).symm)

end Tape

open Mettapedia.GraphTheory.FourColor
open GoertzelV24SimpleGraphTaitBridge
variable {V : Type} {G : SimpleGraph V} {R : V → V → V} [Fintype V] [DecidableRel G.Adj]

theorem supply (t : Tape L) (c : Chart G R (net L)) (g : Geometry G) (r : Rho G R) :
    TaitColorable G := c.colour g r ⟨t.solution⟩

end Unequal

end FourColor.Augment.Local.Helix
