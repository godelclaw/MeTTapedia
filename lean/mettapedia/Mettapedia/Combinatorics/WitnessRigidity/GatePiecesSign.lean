import Mettapedia.Combinatorics.WitnessRigidity.IsolationAnchor
import Mettapedia.Combinatorics.WitnessRigidity.GatePiecesEdges

/-!
# Positive decoding of an isolating index for two shared witness tests
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.GatePieces
open Finset DynamicCover SkipLaw SkipTrace SkipLoad Isolation
open scoped Classical

noncomputable section

variable {I : Type*} [Fintype I] {G : I → I → Prop}

def two : Bool → Finset Bool
  | false => univ
  | true => {true}

theorem success_true (R : Bool → Prop) : Success R two true ↔ R true := by
  constructor
  · rintro ⟨y,⟨hy,h⟩,_⟩
    rwa [← mem_singleton.mp h]
  exact fun h => ⟨true,⟨h,mem_singleton_self _⟩,fun _ e => mem_singleton.mp e.2⟩

theorem success_false (R : Bool → Prop) (h : R false) : Success R two false ↔ ¬ R true := by
  rw [shared_success (F := two) (k := false) h (mem_univ _ : false ∈ two false)]
  simp [two]

theorem two_valid {X : Type*} (R : X → Bool → Prop) : Valid R two := by
  intro x hx
  by_cases h : R x true
  · exact ⟨true,(success_true _).mpr h⟩
  have hh : R x false := by
    rcases hx with ⟨_|_,hr⟩
    · exact hr
    exact (h hr).elim
  exact ⟨false,(success_false _ hh).mpr h⟩

def row (h : ∀ i, ¬ G i i) (x : CrossRead.Bits I) (y : Bool) :=
  (edgeDAG h).yes (.inl y) x

theorem dummy (h : ∀ i, ¬ G i i) (x : CrossRead.Bits I) : row h x false := trivial

theorem edge_success (h : ∀ i, ¬ G i i) (x : CrossRead.Bits I) (j : Bool) :
    Success (row h x) two j ↔ (j = false ↔ Legal G x) := by
  cases j
  · rw [success_false _ (dummy h x)]
    change (¬ ¬ Legal G x) ↔ _
    simp
  rw [success_true]
  change (¬ Legal G x) ↔ _
  simp

/-- An output predicate P returns index false on its positive inputs
and index true elsewhere. Correctness requires success on both branches. -/
def Selects (R : CrossRead.Bits I → Bool → Prop) (P : CrossRead.Bits I → Prop) :=
  ∀ x j, (j = false ↔ P x) → Success (R x) two j

theorem selects_iff (h : ∀ i, ¬ G i i) (P : CrossRead.Bits I → Prop) :
    Selects (row h) P ↔ P = Legal G := by
  constructor
  · intro hs
    funext x
    apply propext
    by_cases hh : P x
    · exact iff_of_true hh (((edge_success _ _ _).mp
        (hs x false (iff_of_true rfl hh))).mp rfl)
    exact iff_of_false hh (fun e => (by decide : true ≠ false) (((edge_success _ _ _).mp
      (hs x true (iff_of_false (by decide : true ≠ false) hh))).mpr e))
  rintro rfl x j hj
  exact (edge_success _ _ _).mpr hj

end

end Mettapedia.Combinatorics.WitnessRigidity.GatePieces
