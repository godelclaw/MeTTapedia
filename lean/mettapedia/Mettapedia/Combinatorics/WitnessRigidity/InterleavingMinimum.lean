import Mettapedia.Combinatorics.WitnessRigidity.InterleavingUniversal
import Mettapedia.Combinatorics.WitnessRigidity.InterleavingOptimal

/-!
# One exact model for all generated positions, with no smaller complete lattice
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
variable {L : Type*} [CompleteLattice L]

def Faithful (R : X → Y → Prop) (F : I → Tree X) (G : J → Tree Y)
    (A : X → L) (B : Y → L) :=
  ∀ g h, Based F g → Based G h → (Joint R g h ↔ g.cost A ≤ h.value B)

theorem canonical :
    Faithful R F G (askPrice R F G) (bidPrice R F G) :=
  fun _ _ hg hh => exact_model hg hh

/-- The order embedding is not required to preserve all joins or meets. -/
def minimum {A : X → L} {B : Y → L}
    (hf : ∀ i, Based F (F i)) (hg : ∀ j, Based G (G j)) (he : Faithful R F G A B) :
    Model R F G ↪o L :=
  minimal (U := fun i => (F i).cost A) (V := fun j => (G j).value B)
    (fun i j => he _ _ (hf i) (hg j))

/-- When outcomes coincide, even the same valuation can be used on both sides. -/
theorem equal_prices {G : J → Tree X} :
    Faithful Eq F G (askPrice Eq F G) (askPrice Eq F G) := by
  intro g h hg hh
  refine ⟨fun p => p.price (fun x y e => by rw [e]),fun he => ?_⟩
  apply (exact_model hg hh).mpr
  exact he.trans (Compares.price (copy h) (price_rule Eq F G))

theorem common_order {G : J → Tree X} {g h : Tree X} (hg : Based F g.dual) (hh : Based G h) :
    g ≤ h ↔ g.value (askPrice Eq F G) ≤ h.value (askPrice Eq F G) := by
  change Joint Eq g.dual h ↔ _
  simpa [Tree.cost] using equal_prices _ _ hg hh

end Mettapedia.Combinatorics.WitnessRigidity.Interleaving
