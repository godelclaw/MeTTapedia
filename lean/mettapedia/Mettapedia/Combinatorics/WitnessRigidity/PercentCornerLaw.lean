import Mettapedia.Combinatorics.WitnessRigidity.PercentCornerPair

/-!
# A local condition on three passing histories
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PercentRead
open Finset CrossRead CrossMass SkipLaw SkipTrace
open scoped Classical

noncomputable section


variable {I B : Type*} {G : I → I → Prop} {x y z p q r : Bits I} {i j : I}
variable {d : B → Block I} {a c : B} {U : Finset I} {P R : Bits I → Prop}
variable {w : Bits I → ℝ}

/-- Change at most one block of the anchor history. -/
def Varies (d : B → Block I) (a : B) (x p : Bits I) :=
  ∀ c, c ≠ a → Agrees x p ((d c).reads x)

/-- A site shared by the two anchor blocks is never a private endpoint
or a skipped center. -/
def single (d : B → Block I) (a c : B) (x : Bits I) (i : I) :=
  i ∉ (d a).reads x ∨ i ∉ (d c).reads x

def tested (G : I → I → Prop) (d : B → Block I) (a c : B) (x : Bits I) (i j : I) :=
  G i j ∧ single d a c x i ∧ single d a c x j

/-- Only three histories need be selected. In the first condition we
keep every block fixed. In the second we take the two varying blocks
of the other histories, keeping the remaining blocks of the anchor. -/
structure Corners (G : I → I → Prop) (d : B → Block I) (P : Bits I → Prop) : Prop where
  fixed : ∀ x, P x → Pass d x → ∀ y, (∀ a, Agrees x y ((d a).reads x)) → Legal G y
  mix : ∀ a c, a ≠ c → ∀ x p q, P x → P p → P q → Pass d x → Pass d p → Pass d q →
    Varies d a x p → Varies d c x q → ∀ y,
    Agrees p y ((d a).reads p) → Agrees q y ((d c).reads q) →
    (∀ k, k ≠ a → k ≠ c → Agrees x y ((d k).reads x)) → Legal (tested G d a c x) y

theorem Corners.restrict (h : Corners G d P) (hs : ∀ x, R x → P x) : Corners G d R :=
  ⟨fun x hx => h.fixed x (hs _ hx),fun a c hn x p q hx hp hq =>
    h.mix a c hn x p q (hs _ hx) (hs _ hp) (hs _ hq)⟩

theorem corners (h : Correct G d) (P : Bits I → Prop) : Corners G d P := by
  constructor
  · intro x _ hx y he
    exact h _ fun a => (d a).pass _ _ (he a) (hx a)
  intro a c _ x p q _ _ _ hx hp hq _ _ y ha hc he
  have hh : Pass d y := by
    intro k
    by_cases hk : k = a
    · subst k
      exact (d a).pass _ _ ha (hp a)
    by_cases hl : k = c
    · subst k
      exact (d c).pass _ _ hc (hq c)
    exact (d k).pass _ _ (he k hk hl) (hx k)
  exact fun _ _ hij => h _ hh hij.1

def pin (x : Bits I) (b : Block I) : Block I where
  reads := b.reads
  accepts y := Agrees x y (b.reads x)
  fixed := b.fixed
  pass := by
    intro y z hy hh i hi
    rw [b.fixed x y hh] at hy
    exact (hy i hi).trans (hh i hi)

theorem Corners.pinned (h : Corners G d P) (hx : P x) (hp : Pass d x) :
    Correct G (fun a => pin x (d a)) := h.fixed x hx hp

end

end Mettapedia.Combinatorics.WitnessRigidity.PercentRead
