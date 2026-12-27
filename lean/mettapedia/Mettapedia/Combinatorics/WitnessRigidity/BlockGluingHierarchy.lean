import Mettapedia.Combinatorics.WitnessRigidity.BlockGluingUniversal
import Mettapedia.Combinatorics.WitnessRigidity.HierarchicalChoiceCuts

/-!
# Exact marginal extension for hierarchical answer prices

Request prices may be asymmetric and need not satisfy any triangle inequality.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BlockGluing
open Finset TournamentOrder Quantile
open scoped Classical

variable {A I K M : Type*} {R : A → A → Prop}
variable [AddCommGroup M] [LinearOrder M] [IsOrderedAddMonoid M]

noncomputable section

open HierarchicalChoice

variable {P : Type*} [LinearOrder P] {e : A → A → P}

theorem fits_equivalence (he : Hierarchy e) (r : P) : Equivalence (Fits e r) := by
  constructor
  · intro a
    exact .inl rfl
  · intro a b hab
    exact hab.imp Eq.symm fun h => (he.sym b a).trans_le h
  · intro a b c hab hbc
    rcases hab with rfl|hab
    · exact hbc
    rcases hbc with rfl|hbc
    · exact .inr hab
    by_cases hac : a = c
    · exact .inl hac
    · exact .inr ((he.strong a b c hac).trans (max_le hab hbc))

theorem fits_mono {r s : P} (hrs : r ≤ s) {a b : A} (h : Fits e r a b) :
    Fits e s a b := h.imp id (fun hl => hl.trans hrs)

theorem fits_nested (he : Hierarchy e) : Nested (Blocks (Fits e)) := by
  rintro _ ⟨r,a,rfl⟩ _ ⟨s,b,rfl⟩ x hx hy
  rcases le_total r s with h|h
  · have eq := fits_equivalence he s
    exact .inl fun _ hz => eq.trans hy (fits_mono h
      ((fits_equivalence he r).trans ((fits_equivalence he r).symm hx) hz))
  · have eq := fits_equivalence he r
    exact .inr fun _ hz => eq.trans hx (fits_mono h
      ((fits_equivalence he s).trans ((fits_equivalence he s).symm hy) hz))

variable [Fintype I] [Fintype A] {μ : I → A → M} {m : M}
variable {d : I → I → P} {ok : I → A → Prop}

/-- This uses the same deterministic rule as the hierarchical choice alternative. -/
theorem hierarchical (he : Hierarchy e)
    (hμ : Rows (A := fun _ : I => A) μ m) (hm : 0 ≤ m)
    (support : ∀ i a, 0 < μ i a → ok i a) :
    Admits (A := fun _ : I => A) (Rule d e ok) μ m ↔
      ∀ i j, Balanced (Fits e (d i j)) (μ i) (μ j) := by
  let G (i j : I) (r : P) := r = d i j
  constructor
  · rintro ⟨s,w,hs,hh⟩ i j
    have h : Admits (A := fun _ : I => A) (Agrees (Fits e) G) μ m := by
      refine ⟨s,w,hs,?_⟩
      rintro x hx i j _ rfl
      exact (hh x hx).2 i j
    exact (local_of_joint h).equal (fits_equivalence he) i j (d i j) rfl
  · intro h
    obtain ⟨ord,hc⟩ := (fits_nested he).order
    obtain ⟨t,w,hs⟩ := exists_sorted hμ hm
    have hb : EqualBlocks (Fits e) G μ := by
      rintro i j _ rfl
      exact h i j
    refine ⟨t,w,hs.toRealizes,?_⟩
    intro x hx
    refine ⟨fun i => support i _ (hs.toRealizes.support hx (hs.pos _ hx) i),fun i j => ?_⟩
    exact ordered (fits_equivalence he) (fun k a => hc _ ⟨k,a,rfl⟩)
      hμ hb hs hx i j (d i j) rfl

end

end Mettapedia.Combinatorics.WitnessRigidity.BlockGluing
