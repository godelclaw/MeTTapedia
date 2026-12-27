import Mettapedia.Combinatorics.WitnessRigidity.PrimitiveRowsRelations

/-!
# Counting the constant rows by the dimension of the relation space

The count is intrinsic to the cofactor vector, even after an injective
change of polynomial coordinates or removal of any common factor.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrimitiveRows
open Finset Matrix MvPolynomial
open scoped Classical

variable {r : ℕ} {σ K R S : Type*}

variable [Field K] {A B : ArrayM r (Poly σ K)} {s : Finset (Fin r)}

theorem independent (h : Full B) (w : s → Row r K)
    (eq : ∀ i, B i.val = C ∘ w i) : LinearIndependent K w := by
  obtain ⟨j,hj⟩ := h
  have det : (B.submatrix id j.succAbove).det ≠ 0 := right_ne_zero_of_mul hj
  have li := (linearIndependent_rows_of_det_ne_zero det).comp
    (fun i : s => i.val) Subtype.val_injective
  rw [Fintype.linearIndependent_iff] at li ⊢
  intro g zero i
  have hit : ∑ l : s, (C (g l) : Poly σ K) •
      (B.submatrix id j.succAbove) l.val = 0 := by
    funext y
    have e := congrArg (C : K →+* Poly σ K) (congrFun zero (j.succAbove y))
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,map_sum,map_mul,
      map_zero,submatrix_apply,id_eq,eq,Function.comp_apply] using e
  exact C_injective σ K (by rw [li _ hit i,map_zero])

theorem Saturated.basis (sat : Saturated A s B) (big : Full A) (h : Reduction A s B) :
    ∃ w : s → Row r K, LinearIndependent K w ∧
      (∀ i, B i.val = C ∘ w i) ∧ relations A = Submodule.span K (Set.range w) := by
  choose w eq using fun i : s => h.fixed i.val i.property
  refine ⟨w,independent h.full w eq,eq,le_antisymm ?_ ?_⟩
  · intro v hv
    obtain ⟨d,c,ne,exp⟩ := sat.expansion big h hv
    exact descend v w ne (c := c) (by simp_rw [← eq]; exact exp)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change (C ∘ w i) ⬝ᵥ cof A = 0
    rw [← eq]
    exact h.kills _

noncomputable def dimension (A : ArrayM r (Poly σ K)) := Module.finrank K (relations A)

theorem Saturated.size (sat : Saturated A s B) (big : Full A) (h : Reduction A s B) :
    dimension A = s.card := by
  obtain ⟨_,li,_,sp⟩ := sat.basis big h
  rw [dimension, sp, finrank_span_eq_card li, Fintype.card_coe]

theorem relations_map {τ : Type*} (f : Poly σ K →+* Poly τ K)
    (inj : Function.Injective f) (onK : ∀ c, f (C c) = C c) :
    relations (A.map f) = relations A := by
  ext v
  change (C ∘ v) ⬝ᵥ cof (A.map f) = 0 ↔ (C ∘ v) ⬝ᵥ cof A = 0
  have equiv := inj.eq_iff (a := (C ∘ v) ⬝ᵥ cof A) (b := 0)
  rw [← equiv]
  simp only [dotProduct,Function.comp_apply, map_sum,map_mul,onK,map_cof,map_zero]

end Mettapedia.Combinatorics.WitnessRigidity.PrimitiveRows
