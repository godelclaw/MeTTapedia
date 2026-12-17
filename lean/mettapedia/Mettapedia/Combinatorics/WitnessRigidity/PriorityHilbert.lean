import Mettapedia.Combinatorics.WitnessRigidity.PriorityFaces

/-!
# Exact restriction ranks on downward closed domains

Distinct surviving monomials remain independent under restriction to
a downward closed domain. The disappearing ones vanish identically.
This gives a rank difference with a purely combinatorial meaning.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Priority

variable {J : Type*} [Fintype J] [DecidableEq J] {K : Type*} [Field K]
  {A D E : Finset (Finset J)} {x y : Finset J} {k d : ℕ}
variable {I : Type*} [LinearOrder I] {S : Finset I} {B : I → Finset J → Prop}

open Module

theorem rank_lower (K : Type*) [Field K] (A D : Finset (Finset J)) :
    (A ∩ D).card ≤ rankOn (space K A) D := by
  have g := (face_chain (A := A ∩ D) inter_subset_right).gap (Subset.refl _)
    (face_certifies (K := K) (A := A) inter_subset_left) (Set.empty_subset _)
    (by simp)
  rw [names_card] at g
  exact le_trans (Nat.le_add_right ..) g

theorem rank_faces (K : Type*) [Field K] (A : Finset (Finset J)) (d : Downward D) :
    rankOn (space K A) D = (A ∩ D).card := by
  classical
  refine le_antisymm ?_ (rank_lower ..)
  let row (t : Finset J) (x : D) := monomial K t x
  let G := (A ∩ D).image row
  let W := Submodule.span K (↑G : Set (D → K))
  have sub : (evaluateOn (space K A) D).range ≤ W := by
    rintro _ ⟨⟨f,h⟩,rfl⟩
    change (fun x : D => f x) ∈ W
    unfold space at h
    induction h using Submodule.span_induction with
    | mem g e =>
      obtain ⟨t,ht,rfl⟩ := e
      by_cases good : t ∈ D
      · exact Submodule.subset_span (show row t ∈ G from mem_image.mpr
          ⟨t,mem_inter.mpr ⟨ht,good⟩,rfl⟩)
      have e : (fun x : D => monomial K t x) = 0 := by
        funext x
        exact ite_eq_right (fun hs => good (d x.property hs))
      rw [e]
      exact W.zero_mem
    | zero => exact W.zero_mem
    | add _ _ _ _ a b => exact W.add_mem a b
    | smul a _ _ h => exact W.smul_mem a h
  exact (Submodule.finrank_mono sub).trans
    ((finrank_span_finset_le_card G).trans card_image_le)

theorem gap_faces (h : Certifies (space K A) B D S) (d : Downward D) (e : Downward E)
    (eq : solutions B D S = ↑E) (k : ℕ) :
    (core B D k S).card ≤ k * ((A ∩ D) \ E).card := by
  have sub : E ⊆ D := fun _ hx =>
    (show _ ∈ solutions B D S by rw [eq]; exact hx).1
  have gap := h.gap k
  rw [eq,rank_faces _ _ d,rank_faces _ _ e] at gap
  have le : A ∩ E ⊆ A ∩ D := inter_subset_inter (Subset.refl _) sub
  have size := card_sdiff_add_card_eq_card le
  have same : (A ∩ D) \ (A ∩ E) = (A ∩ D) \ E := by
    ext x; simp; tauto
  rw [same] at size
  rw [← size,mul_add] at gap
  exact Nat.le_of_add_le_add_right gap

end Priority

end Mettapedia.Combinatorics.WitnessRigidity
