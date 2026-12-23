import Mettapedia.Combinatorics.WitnessRigidity.InterleavingPolars

/-!
# Joint success is exactly order in all complete lattices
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
theorem all_based (g : Tree X) : Based id g := by
  induction g with
  | done x => exact ⟨_,rfl⟩
  | choose a _ ih => exact ⟨⟨_,rfl⟩,ih⟩
  | reveal a _ ih => exact ih

theorem universal : Joint R g h ↔
    ∀ (L : Type (max (u+1) (v+1))) [CompleteLattice L] (A : X → L) (B : Y → L),
      (∀ x y, R x y → A x ≤ B y) → g.cost A ≤ h.value B := by
  refine ⟨fun p _ _ _ _ => p.price,fun e => ?_⟩
  exact (exact_model (all_based g) (all_based h)).mpr
    (e (Model R id id) _ _ (price_rule R id id))

theorem lattice_order {f : Tree X} : g ≤ f ↔
    ∀ (L : Type (u+1)) [CompleteLattice L] (A : X → L), g.value A ≤ f.value A := by
  change Joint Eq g.dual f ↔ _
  constructor
  · intro p L _ A
    exact Compares.price (R := Eq) (g := g) p (fun x y e => by rw [e])
  intro h
  apply universal.mpr
  intro L _ A B e
  have hh (t : Tree X) : t.value A ≤ t.value B :=
    Compares.price (copy t) e
  simpa [Tree.cost] using (h L A).trans (hh f)

end Mettapedia.Combinatorics.WitnessRigidity.Interleaving
