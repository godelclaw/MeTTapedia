import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Set.Finite.Basic

/-!
# A rule and a counterrule over an ordered scale

Only the costs of unequal pairs matter. No zero, addition or multiplication is needed.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.HierarchicalChoice
open Finset
open scoped Classical
variable {X Y P : Type*} [LinearOrder P]
variable {d : X → X → P} {e : Y → Y → P} {R : X → Y → Prop}
variable {s : Set X} {t : Finset Y} {a : P}


structure Hierarchy (d : X → X → P) : Prop where
  sym : ∀ x y, d x y = d y x
  strong : ∀ x y z, x ≠ z → d x z ≤ max (d x y) (d y z)

def Close (d : X → X → P) (a : P) (x y : X) := x = y ∨ d x y < a

def block (d : X → X → P) (a : P) (s : Set X) (x : X) :=
  {u | u ∈ s ∧ Close d a x u}

/-- One acceptable answer per request. A change of answer must be affordable. -/
def Rule (d : X → X → P) (e : Y → Y → P) (R : X → Y → Prop) (f : X → Y) :=
  (∀ x, R x (f x)) ∧ ∀ x x', f x = f x' ∨ e (f x) (f x') ≤ d x x'

/-- Name a rejecting request for each answer. Changing requests must cost strictly less. -/
def Counter (d : X → X → P) (e : Y → Y → P) (R : X → Y → Prop) (g : Y → X) :=
  (∀ y, ¬ R (g y) y) ∧ ∀ y y', g y = g y' ∨ d (g y) (g y') < e y y'

def Wins (d : X → X → P) (e : Y → Y → P) (R : X → Y → Prop)
    (s : Set X) (t : Finset Y) :=
  ∃ f : X → Y, (∀ x ∈ s, f x ∈ t ∧ R x (f x)) ∧
    ∀ x ∈ s, ∀ u ∈ s, f x = f u ∨ e (f x) (f u) ≤ d x u

def Blocks (d : X → X → P) (e : Y → Y → P) (R : X → Y → Prop)
    (s : Set X) (t : Finset Y) :=
  ∃ g : Y → X, (∀ y ∈ t, g y ∈ s ∧ ¬ R (g y) y) ∧
    ∀ y ∈ t, ∀ v ∈ t, g y = g v ∨ d (g y) (g v) < e y v

theorem excluded [Finite Y] [Nonempty Y] {f : X → Y} {g : Y → X} (hf : Rule d e R f)
    (hg : Counter d e R g) : False := by
  let _ := Fintype.ofFinite Y
  obtain ⟨y,_,hy⟩ := exists_min_image (univ : Finset Y) (fun y => e y (f (g y)))
    univ_nonempty
  let z := f (g y)
  have he : g y ≠ g z := by
    intro hah
    exact hg.1 z (hah ▸ hf.1 (g y))
  have hl := (hg.2 y z).resolve_left he
  have hh : f (g y) ≠ f (g z) := fun h => hg.1 z (show R (g z) (f (g y)) from h.symm ▸ hf.1 (g z))
  exact ((hf.2 _ _).resolve_left hh).trans_lt hl |>.not_ge (hy z (mem_univ _))

end Mettapedia.Combinatorics.WitnessRigidity.HierarchicalChoice
