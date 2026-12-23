import Mettapedia.Combinatorics.WitnessRigidity.InterleavingValue

/-!
# Generation by terminal and controller positions
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Interleaving
open Set
open scoped Classical
universe u v w
variable {X : Type u} {Y : Type v} {Z : Type w}
variable {g : Tree X} {h : Tree Y} {k : Tree Z}
variable {R : X → Y → Prop} {S : Y → Z → Prop} {T : X → Z → Prop}
variable {I J : Type*} {F : I → Tree X} {G : J → Tree Y}
open Concept
/-- Reveals need no generators. Their denotations are determined by those
of their continuations. Repeated positions may share a single index. -/
def Based (F : I → Tree X) : Tree X → Prop
  | .done x => ∃ i, F i = .done x
  | .choose a f => (∃ i, F i = .choose a f) ∧ ∀ t, Based F (f t)
  | .reveal _ f => ∀ t, Based F (f t)

def table (R : X → Y → Prop) (F : I → Tree X) (G : J → Tree Y) (i : I) (j : J) :=
  Joint R (F i) (G j)

abbrev Model (R : X → Y → Prop) (F : I → Tree X) (G : J → Tree Y) :=
  Concept I J (table R F G)

def askPrice (R : X → Y → Prop) (F : I → Tree X) (G : J → Tree Y) (x : X) : Model R F G :=
  ofObjects (table R F G) {i | F i = .done x}

def bidPrice (R : X → Y → Prop) (F : I → Tree X) (G : J → Tree Y) (y : Y) : Model R F G :=
  ofAttributes (table R F G) {j | G j = .done y}

theorem price_rule (R : X → Y → Prop) (F : I → Tree X) (G : J → Tree Y)
    (x : X) (y : Y) (h : R x y) : askPrice R F G x ≤ bidPrice R F G y := by
  apply ofObjects_le_iff.mpr
  intro i hi
  change ∀ ⦃j : J⦄, G j = .done y → Joint R (F i) (G j)
  intro j hj
  change F i = .done x at hi
  change G j = .done y at hj
  rw [hi,hj]
  exact .endAt h

theorem in_extent (z : Model R F G) (i : I) :
    i ∈ z.extent ↔ ∀ j ∈ z.intent, Joint R (F i) (G j) := by
  rw [← z.lowerPolar_intent]
  exact mem_lowerPolar_iff

theorem in_intent (z : Model R F G) (j : J) :
    j ∈ z.intent ↔ ∀ i ∈ z.extent, Joint R (F i) (G j) := by
  rw [← z.upperPolar_extent]
  exact mem_upperPolar_iff

end Mettapedia.Combinatorics.WitnessRigidity.Interleaving
