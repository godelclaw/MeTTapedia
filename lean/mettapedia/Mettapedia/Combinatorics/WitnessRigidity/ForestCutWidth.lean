import Mettapedia.Combinatorics.WitnessRigidity.ForestCutPack

/-!
# Every ordered price assignment has the same width on a forest
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ForestCut
open Finset DynamicCover Profile Priced SpokeFit MenuForce BinaryGrid
open scoped Classical

variable {V : Type} [Fintype V] {E : V → V → Prop}
variable (sym : Std.Symm E) (irr : ∀ i, ¬E i i) (a b : ℕ)

theorem price_mono {X Y P : Type*} [Preorder P] {R : X → Y → Prop}
    {t : Finset X} (p : X → Y → P) :
    freeWidth R t ≤ width R p t := by
  apply width_le_iff.mpr
  intro s sub h
  apply card_le_width sub
  intro v hv
  obtain ⟨y,hit,only⟩ := h v hv
  exact ⟨y,hit,fun _ hu test _ => only _ hu test le_rfl⟩

theorem Pack.matches (P : Pack E univ) (i j : P.I) :
    (corona E sym irr a b).relation (pad a (P.test i)) (pad b (P.word j)) ↔ i = j := by
  rw [corona_row]
  have proper : Proper E (P.word j) :=
    fun u v => P.legal j u (mem_univ _) v (mem_univ _)
  change Row E (P.test i) (P.word j) ↔ _
  rw [← P.diag]
  simp [Avoid,Row,proper]

theorem Forest.lower (h : Forest E) :
    2^Fintype.card V ≤ freeWidth (corona E sym irr a b).relation univ := by
  obtain ⟨P⟩ := h.pack sym irr univ
  have size := P.size
  rw [card_univ] at size
  let e := (Fintype.equivFinOfCardEq size).symm
  apply free_iff.mpr
  refine ⟨fun i => pad a (P.test (e i)),fun j => pad b (P.word (e j)),
    ?_,fun _ => mem_univ _,fun _ => (P.matches sym irr a b _ _).mpr rfl,?_⟩
  · intro i j eq
    apply e.injective
    apply (P.matches sym irr a b _ _).mp
    rw [show pad a (P.test (e i)) = pad a (P.test (e j)) from eq]
    exact (P.matches sym irr a b _ _).mpr rfl
  intro i j _ hit
  exact e.injective ((P.matches sym irr a b _ _).mp hit)

theorem Forest.ordered (h : Forest E) {P : Type*} [LinearOrder P]
    (p : ((corona E sym irr a b).A → Colour) → P) :
    width (corona E sym irr a b).relation (fixed p) univ = 2^Fintype.card V :=
  le_antisymm (limit_ordered sym irr a b p) ((h.lower sym irr a b).trans (price_mono _))

theorem Forest.binary (h : Forest E) {K : Type*} [Field K] (zero : (2:K) = 0) :
    (corona E sym irr a b).cost K = 2^Fintype.card V :=
  le_antisymm (limit sym irr a b zero)
    ((h.lower sym irr a b).trans (MenuForce.compare (fits_table K _)))

end Mettapedia.Combinatorics.WitnessRigidity.ForestCut
