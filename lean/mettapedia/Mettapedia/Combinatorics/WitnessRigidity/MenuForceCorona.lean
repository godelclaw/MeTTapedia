import Mettapedia.Combinatorics.WitnessRigidity.MenuForceRoots

/-!
# An induced matching within a factor of three halves per component
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.MenuForce
open Finset DynamicCover Profile Priced SpokeFit
open scoped Classical

variable {V : Type} [Fintype V] {E : V → V → Prop} {s : Finset V}
variable (sym : Std.Symm E) (irr : ∀ i, ¬E i i) (a b : ℕ)

theorem compare {X Y K : Type*} [Fintype X] [Fintype Y] [Field K]
    {R : X → Y → Prop} {M : Matrix X Y K} (fit : Fits R M) :
    freeWidth R univ ≤ M.rank := ordered_bound fit (fun _ => (0 : ℕ))

theorem Reaches.leaves (h : Reaches E s) :
    2^s.card * hits (Proper E) ≤ 3^s.card * freeWidth (corona E sym irr a b).relation univ := by
  refine h.width (X := (corona E sym irr a b).A → Colour)
    (Y := (corona E sym irr a b).B → Colour) (R := (corona E sym irr a b).relation)
    (pad a) (pad b) ?_
  intro x y
  exact corona_row E sym irr a b (pad a x) (pad b y)

theorem Reaches.sandwich (h : Reaches E s) (K : Type*) [Field K] :
    2^s.card * hits (Proper E) ≤ 3^s.card * freeWidth (corona E sym irr a b).relation univ ∧
    freeWidth (corona E sym irr a b).relation univ ≤ (corona E sym irr a b).cost K ∧
    (corona E sym irr a b).cost K ≤ hits (Proper E) :=
  ⟨h.leaves sym irr a b,compare (fits_table K _),corona_cost E sym irr a b K⟩

theorem connected {u : V} (h : ∀ v, Relation.ReflTransGen E u v) :
    2 * hits (Proper E) ≤ 3 * freeWidth (corona E sym irr a b).relation univ := by
  have root : Reaches E {u} := fun v => ⟨u,mem_singleton_self _,h v⟩
  simpa using root.leaves sym irr a b

theorem ordered {P : Type*} [LinearOrder P] (p : (V ⊕ Fin a → Colour) → P) :
    width (corona E sym irr a b).relation (fixed p) univ ≤ hits (Proper E) :=
  (ordered_bound (fits_table ℚ _) p).trans (corona_cost E sym irr a b ℚ)

end Mettapedia.Combinatorics.WitnessRigidity.MenuForce
