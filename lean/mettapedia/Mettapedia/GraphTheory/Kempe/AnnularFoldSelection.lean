import Mettapedia.GraphTheory.FourColor.KempeChainCertificate
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

/-! # Unlocking a neighbour identification in two triangular rim cells

Four permitted identifications involve two consecutive boundary vertices.
If a proper four-colouring admits none, its four outer observations alternate
between two colours and its inner observations use the complementary pair.
A planar complementary-connection alternative then supplies one actual
component switch admitting an identification. No colouring table is used.
-/

namespace Mettapedia.GraphTheory.Kempe.AnnularFoldSelection

open SimpleGraph
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate

variable {V α : Type*} {G : SimpleGraph V}

/-- The complete incidences needed at two consecutive outer vertices.
The surrounding graph and the lengths of its components are unrestricted. -/
structure Cells (G : SimpleGraph V) where
  outer : Fin 4 → V
  inner : Fin 3 → V
  rim : ∀ i : Fin 3, G.Adj (outer i.castSucc) (outer i.succ)
  spokes : G.Adj (outer 0) (inner 0) ∧ G.Adj (outer 1) (inner 0) ∧
    G.Adj (outer 1) (inner 1) ∧ G.Adj (outer 2) (inner 1) ∧
    G.Adj (outer 2) (inner 2) ∧ G.Adj (outer 3) (inner 2)
  inner_edges : G.Adj (inner 0) (inner 1) ∧ G.Adj (inner 1) (inner 2)

namespace Cells

variable (s : Cells G)

/-- The equality needed to descend a colouring through one of four
specified identifications. Properness separately excludes folded edges. -/
def Foldable (C : G.Coloring α) : Prop :=
  C (s.outer 0) = C (s.inner 1) ∨ C (s.outer 2) = C (s.inner 0) ∨
  C (s.outer 1) = C (s.inner 2) ∨ C (s.outer 3) = C (s.inner 1)

private theorem endpoints_equal [Fintype α] (small : Fintype.card α ≤ 4)
    (a b c d z : α) (ab : a ≠ b) (ac : a ≠ c) (az : a ≠ z)
    (bc : b ≠ c) (bd : b ≠ d) (bz : b ≠ z)
    (cd : c ≠ d) (cz : c ≠ z) (dz : d ≠ z) : a = d := by
  by_contra ad
  have injective : Function.Injective (fun i : Fin 5 => ![a,b,c,d,z] i) := by
    intro i j same
    fin_cases i <;> fin_cases j <;> simp_all
  have count := Fintype.card_le_of_injective _ injective
  simp only [Fintype.card_fin] at count
  omega

/-- Blocking both opposite identifications forces the two outer neighbours
of each centre to have the same colour. This uses only five observations. -/
theorem blocked_alternates [Fintype α] (small : Fintype.card α ≤ 4)
    (C : G.Coloring α) (blocked : ¬ s.Foldable C) :
    C (s.outer 0) = C (s.outer 2) ∧ C (s.outer 1) = C (s.outer 3) := by
  have bad : C (s.outer 0) ≠ C (s.inner 1) ∧
      C (s.outer 2) ≠ C (s.inner 0) ∧
      C (s.outer 1) ≠ C (s.inner 2) ∧
      C (s.outer 3) ≠ C (s.inner 1) := by
    simpa only [Foldable, not_or] using blocked
  constructor
  · exact endpoints_equal small _ _ _ _ _
      (C.valid s.spokes.1) bad.1 (C.valid (s.rim 0))
      (C.valid s.inner_edges.1) bad.2.1.symm (C.valid s.spokes.2.1).symm
      (C.valid s.spokes.2.2.2.1).symm (C.valid s.spokes.2.2.1).symm
      (C.valid (s.rim 1)).symm
  · exact endpoints_equal small _ _ _ _ _
      (C.valid s.spokes.2.2.1) bad.2.2.1 (C.valid (s.rim 1))
      (C.valid s.inner_edges.2) bad.2.2.2.symm
      (C.valid s.spokes.2.2.2.1).symm
      (C.valid s.spokes.2.2.2.2.2).symm (C.valid s.spokes.2.2.2.2.1).symm
      (C.valid (s.rim 2)).symm

/-- The two anchored colour pairs are disjoint when all four
identifications are blocked. Their components therefore share no vertex. -/
theorem blocked_complementary [Fintype α] (small : Fintype.card α ≤ 4)
    (C : G.Coloring α) (blocked : ¬ s.Foldable C) :
    ∀ e, (e = C (s.outer 0) ∨ e = C (s.inner 1)) →
      (e = C (s.outer 1) ∨ e = C (s.inner 2)) → False := by
  have bad : C (s.outer 0) ≠ C (s.inner 1) ∧
      C (s.outer 2) ≠ C (s.inner 0) ∧
      C (s.outer 1) ≠ C (s.inner 2) ∧
      C (s.outer 3) ≠ C (s.inner 1) := by
    simpa only [Foldable, not_or] using blocked
  have same := s.blocked_alternates small C blocked
  rintro e (rfl | rfl) <;> rintro (h | h)
  · exact C.valid (s.rim 0) h
  · exact C.valid s.spokes.2.2.2.2.1 (same.1.symm.trans h)
  · exact C.valid s.spokes.2.2.1 h.symm
  · exact C.valid s.inner_edges.2 h

variable [DecidableEq α]

/-- A complementary planar separation supplies a single physical switch
that unlocks a specified identification. The alternative concerns actual
whole components; it does not select their boundary effects independently. -/
theorem unlock [Fintype α] (small : Fintype.card α ≤ 4)
    (C : G.Coloring α) (blocked : ¬ s.Foldable C)
    (alternative :
      s.outer 2 ∉ C.kempeComponentSet (C (s.outer 0)) (C (s.inner 1))
        ((C.bicoloredSubgraph (C (s.outer 0)) (C (s.inner 1))).connectedComponentMk
          ⟨s.outer 0, Or.inl rfl⟩) ∨
      s.outer 3 ∉ C.kempeComponentSet (C (s.outer 1)) (C (s.inner 2))
        ((C.bicoloredSubgraph (C (s.outer 1)) (C (s.inner 2))).connectedComponentMk
          ⟨s.outer 1, Or.inl rfl⟩)) :
    ∃ D : G.Coloring α, ∃ h : History C D, h.length = 1 ∧ s.Foldable D := by
  have same := s.blocked_alternates small C blocked
  rcases alternative with separate | separate
  · let a := C (s.outer 0)
    let c := C (s.inner 1)
    let K := (C.bicoloredSubgraph a c).connectedComponentMk
      ⟨s.outer 0, Or.inl rfl⟩
    have root : s.outer 0 ∈ C.kempeComponentSet a c K :=
      C.mem_kempeComponentSet_self (Or.inl rfl)
    have fixed : s.inner 1 ∉ C.kempeComponentSet a c K := fun hit =>
      separate (C.mem_kempeComponentSet_of_adj hit s.spokes.2.2.2.1.symm
        (Or.inl same.1.symm))
    let D := C.swapOnKempeComponent a c K
    refine ⟨D, .cons (.switch C a c K) (.refl _), rfl, Or.inl ?_⟩
    change C.swapOnKempeComponent a c K (s.outer 0) =
      C.swapOnKempeComponent a c K (s.inner 1)
    rw [C.swapOnKempeComponent_apply_of_mem root,
      C.swapOnKempeComponent_apply_of_not_mem fixed]
    exact Equiv.swap_apply_left _ _
  · let b := C (s.outer 1)
    let d := C (s.inner 2)
    let K := (C.bicoloredSubgraph b d).connectedComponentMk
      ⟨s.outer 1, Or.inl rfl⟩
    have root : s.outer 1 ∈ C.kempeComponentSet b d K :=
      C.mem_kempeComponentSet_self (Or.inl rfl)
    have fixed : s.inner 2 ∉ C.kempeComponentSet b d K := fun hit =>
      separate (C.mem_kempeComponentSet_of_adj hit s.spokes.2.2.2.2.2.symm
        (Or.inl same.2.symm))
    let D := C.swapOnKempeComponent b d K
    refine ⟨D, .cons (.switch C b d K) (.refl _), rfl,
      Or.inr (Or.inr (Or.inl ?_))⟩
    change C.swapOnKempeComponent b d K (s.outer 1) =
      C.swapOnKempeComponent b d K (s.inner 2)
    rw [C.swapOnKempeComponent_apply_of_mem root,
      C.swapOnKempeComponent_apply_of_not_mem fixed]
    exact Equiv.swap_apply_left _ _

end Cells
end Mettapedia.GraphTheory.Kempe.AnnularFoldSelection
