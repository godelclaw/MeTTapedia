import Mettapedia.Combinatorics.WitnessRigidity.Spokes

/-!
# Composing balanced interval partitions

Biró, Howard, Keller, Trotter and Young prove their Theorem 2.1
using two colors. Here we compose colorings along any binary tree.
The left color takes priority when present. A sign reversal on the
left handles an odd number of groups on the right.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace DeMorgan

namespace Diagram

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {m n s : ℕ} {u : ℤ → K} {i j : ℤ}
variable {D E : Diagram} {P Q : D.Out → Prop} {R : E.Out → Prop} {a : Bool}
variable {p : Probe D} {q : Probe E} {t : Probe D}
variable {A B : D.Out → Prop} {X Y : E.Out → Prop} {W : Diagram} {S : W.Out → Prop}
  {w : Probe W}

structure Probe.Colors (p : Probe D) (K : Type*) [Field K] (m : ℕ)
    (P A B : D.Out → Prop) (i j : ℤ) : Prop where
  split : ∀ x, P x ↔ A x ∨ B x
  apart : ∀ x, A x → ¬ B x
  red : p.Single K m A i
  notRed : p.Single K m (fun x => ¬ A x) j
  blue : p.Single K m B (-i)
  notBlue : p.Single K m (fun x => ¬ B x) (-j)

theorem Probe.Group.colors (h : p.Group K m P) :
    p.Colors K m P (fun _ => False) P 0 1 where
  split := fun _ => by simp
  apart := fun _ e => e.elim
  red := Tiling.empty p
  notRed := by simpa using h.free
  blue := h.hit
  notBlue := h.failure

omit [LinearOrder K] [IsStrictOrderedRing K]

theorem Probe.Colors.swap (h : p.Colors K m P A B i j) :
    p.Colors K m P B A (-i) (-j) where
  split := fun x => (h.split x).trans or_comm
  apart := fun x b a => h.apart x a b
  red := h.blue
  notRed := h.notBlue
  blue := by simpa using h.red
  notBlue := by simpa using h.notRed

theorem Probe.Single.shift (h : p.Single K m P i) (e : i = j) :
    p.Single K m P j := e ▸ h

/-- Two products for each color and two for each complement. -/
theorem Probe.Colors.compose {k l : ℤ}
    (h : p.Colors K m P A B i j) (g : q.Colors K m R X Y k l)
    (e : k-l = i+j) (a : Bool) :
    ∃ U V, (p.prod q a).Colors K m (fun z => P z.1 ∨ R z.2) U V (i+l) (j+l) := by
  let U : (node a D E).Out → Prop := fun z =>
    (A z.1 ∧ ¬X z.2) ∨ (¬B z.1 ∧ X z.2)
  let V : (node a D E).Out → Prop := fun z =>
    (B z.1 ∧ ¬Y z.2) ∨ (¬A z.1 ∧ Y z.2)
  refine ⟨U,V,?_,?_,?_,?_,?_,?_⟩
  · intro z
    rw [h.split,g.split]
    have x := h.apart z.1
    have y := g.apart z.2
    unfold U V
    tauto
  · intro z
    have x := h.apart z.1
    have y := g.apart z.2
    unfold U V
    tauto
  · exact (h.red.prod g.notRed a).join ((h.notBlue.prod g.red a).shift (by omega))
      (fun _ x y => x.2 y.2)
  · apply ((h.notRed.prod g.notRed a).join ((h.blue.prod g.red a).shift (by omega))
      (fun _ x y => x.2 y.2)).congr
    intro z
    unfold U
    tauto
  · rw [neg_add]
    exact (h.blue.prod g.notBlue a).join ((h.notRed.prod g.blue a).shift (by omega))
      (fun _ x y => x.2 y.2)
  rw [neg_add]
  apply ((h.notBlue.prod g.notBlue a).join ((h.red.prod g.blue a).shift (by omega))
    (fun _ x y => x.2 y.2)).congr
  intro z
  unfold V
  tauto

theorem Probe.Colors.join (h : p.Colors K m P A B i j) :
    p.Tiling K m P (fun k => k = i ∨ k = -i) := by
  apply (Tiling.join (h.red.mono (g := fun k => k = i ∨ k = -i) fun _ w => .inl w)
    (h.blue.mono fun _ w => .inr w) h.apart).congr
  exact fun x => (h.split x).symm

def Probe.Colorable (p : Probe D) (K : Type*) [Field K] (m s : ℕ) (P : D.Out → Prop) : Prop :=
  ∃ A B, p.Colors K m P A B (1 - ↑(s%2)) (↑(s%2))

theorem Probe.Colorable.prod (h : p.Colorable K m s P) (g : q.Colorable K m n R) (a : Bool) :
    (p.prod q a).Colorable K m (s+n) (fun z => P z.1 ∨ R z.2) := by
  obtain ⟨A,B,h⟩ := h
  obtain ⟨X,Y,g⟩ := g
  rcases Nat.mod_two_eq_zero_or_one n with e|e
  · obtain ⟨U,V,r⟩ := h.compose g (by omega) a
    refine ⟨U,V,?_⟩
    rwa [show 1 - (↑((s+n)%2):ℤ) = 1 - ↑(s%2) + ↑(n%2) by omega,
      show (↑((s+n)%2):ℤ) = ↑(s%2) + ↑(n%2) by omega]
  obtain ⟨U,V,r⟩ := h.swap.compose g (by omega) a
  refine ⟨U,V,?_⟩
  rwa [show 1 - (↑((s+n)%2):ℤ) = -(1 - ↑(s%2)) + ↑(n%2) by omega,
    show (↑((s+n)%2):ℤ) = -↑(s%2) + ↑(n%2) by omega]

theorem Probe.Colorable.odd (h : p.Colorable K m (2*s+1) P) : p.Single K m P 0 := by
  obtain ⟨A,B,h⟩ := h
  apply h.join.mono
  intro i e
  omega

theorem Probe.Colorable.even (h : p.Colorable K m (2*s+2) P) :
    p.Tiling K m P (fun z => z = 1 ∨ z = -1) := by
  obtain ⟨A,B,h⟩ := h
  apply h.join.mono
  intro i e
  omega

end Diagram

end DeMorgan

end Mettapedia.Combinatorics.WitnessRigidity
