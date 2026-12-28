import Mettapedia.Combinatorics.WitnessRigidity.SkipEdgeOrient

/-!
# All privately divided free edges give a matching, including those with an occupied end
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SkipEdge
open Finset CrossMass CrossRead SkipLaw SkipTrace
open scoped Classical

variable {I B : Type*}

noncomputable section

variable {G : I → I → Prop} {x y z : Bits I} {i j : I} {U F : Finset I}
variable {b : Block I} {d : B → Block I} {a c : B} {w m : Bits I → ℝ} {P : Bits I → Prop}
variable {H K : Finset (I × I)} {p q : I × I} {O : Bits I → Finset I}
variable [Fintype I]
variable [Fintype B] {h r e : ℕ}

def Selected (G : I → I → Prop) (K : Finset (I × I)) (d : B → Block I) (a c : B)
    (z x : Bits I) (u v : Fin h → I) :=
  Matching (residual G (excluded K)) (view I) (view I)
    (recordOf (d a) (excluded K) z x) (recordOf (d c) (excluded K) z x) u v ∧
    ∀ j, Link (lhs K) (rhs K) (u j) (v j)

theorem selection (hg : Induced G K) (hs : ∀ i j, G i j → G j i)
    (hn : a ≠ c) (ha : Agrees z x (excluded K))
    (hk : K = released G H (outside d a c) x)
    (hc : (cuts G H d a c x).card = h) :
    ∃ u v : Fin h → I, Selected G K d a c z x u v := by
  let L := cuts G H d a c x
  let f : Fin h ≃ L := (Fintype.equivFinOfCardEq ((Fintype.card_coe L).trans hc)).symm
  let g (j : Fin h) := (f j).val
  have ht (j : Fin h) : g j ∈ cuts G H d a c x := (f j).property
  have hin (j : Fin h) : g j ∈ K := hk.symm ▸ cuts_released (ht j)
  have he (j : Fin h) := induced_edge hg hs (hin j) d a x
  have hp (j : Fin h) := order_ok hn (mem_filter.mp (ht j)).2.1
  refine ⟨_,_,⟨hg.orient hin (Subtype.val_injective.comp f.injective) d a x,?_,?_,
    fun j => (he j).1⟩,fun j => (he j).2⟩
  · intro j
    rw [reads_id _ ha]
    exact mem_sdiff.mpr ⟨(hp j).1.1,(he j).1.2.1⟩
  · intro j
    rw [reads_id _ ha]
    exact mem_sdiff.mpr ⟨(hp j).2.1,(he j).1.2.2⟩

structure Direct (G : I → I → Prop) (H : Finset (I × I)) (d : B → Block I)
    (a c : B) (h r : ℕ) (x : Bits I) : Prop where
  pass : Pass d x
  clean : clash H d a c x = ∅
  all : (cuts G H d a c x).card = h
  active : (lit G H d a c x).card = r

end

end Mettapedia.Combinatorics.WitnessRigidity.SkipEdge
