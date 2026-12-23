import Mettapedia.Combinatorics.WitnessRigidity.HierarchicalChoiceBase

/-!
# Only thresholds tested by a distinct pair on the other side matter
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.HierarchicalChoice
open Finset
open scoped Classical
variable {X Y P : Type*} [LinearOrder P]
variable {d : X → X → P} {e : Y → Y → P} {R : X → Y → Prop}
variable {s : Set X} {t : Finset Y} {a : P}


def Fits (e : Y → Y → P) (a : P) (y v : Y) := y = v ∨ e y v ≤ a

def Chain {Z : Type*} (A : Z → Z → Prop) :=
  ∀ x y z, A x y → A y z → A x z

structure Cuts (d : X → X → P) (e : Y → Y → P) : Prop where
  requests : ∀ y v, y ≠ v → Chain (Close d (e y v))
  answers : ∀ x u, x ≠ u → Chain (Fits e (d x u))

def Sym (d : X → X → P) := ∀ x u, d x u = d u x

theorem cuts (hd : Hierarchy d) (he : Hierarchy e) : Cuts d e := by
  constructor
  · intro y v _ x u z h k
    rcases h with rfl|h
    · exact k
    rcases k with rfl|k
    · exact Or.inr h
    by_cases hx : x = z
    · exact Or.inl hx
    exact Or.inr ((hd.strong x u z hx).trans_lt (max_lt h k))
  intro x u _ y v w h k
  rcases h with rfl|h
  · exact k
  rcases k with rfl|k
  · exact Or.inr h
  by_cases hy : y = w
  · exact Or.inl hy
  exact Or.inr ((he.strong y v w hy).trans (max_le h k))

def Together (d : X → X → P) (e : Y → Y → P) (a : P) (y v : Y) :=
  y = v ∨ ∃ x u, x ≠ u ∧ d x u < a ∧ e y v ≤ d x u

theorem joint (hc : Cuts d e) (a : P) : Chain (Together d e a) := by
  intro y v w h k
  rcases h with rfl|⟨x,u,hu,hl,hh⟩
  · exact k
  rcases k with rfl|⟨z,t,ht,hb,hr⟩
  · exact Or.inr ⟨x,u,hu,hl,hh⟩
  rcases le_total (d x u) (d z t) with ha|ha
  · exact (hc.answers z t ht y v w (Or.inr (hh.trans ha)) (Or.inr hr)).imp_right fun h =>
      ⟨z,t,ht,hb,h⟩
  exact (hc.answers x u hu y v w (Or.inr hh) (Or.inr (hr.trans ha))).imp_right fun h =>
    ⟨x,u,hu,hl,h⟩

end Mettapedia.Combinatorics.WitnessRigidity.HierarchicalChoice
