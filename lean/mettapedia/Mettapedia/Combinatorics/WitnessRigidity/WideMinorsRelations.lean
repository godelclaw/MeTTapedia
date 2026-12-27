import Mettapedia.Combinatorics.WitnessRigidity.WideMinorsReplace
import Mettapedia.Combinatorics.WitnessRigidity.PrimitiveRowsDimension

/-!
# A basis of the constant part of a rectangular row space
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WideMinors
open Finset Matrix MvPolynomial
open scoped Classical

variable {r : ℕ} {σ K R S I J : Type*}

open PrimitiveRows

variable [Field K] {A B : Table r J (Poly σ K)} {s : Finset (Fin r)}

def constants (A : Table r J (Poly σ K)) : Submodule K (J → K) where
  carrier := {v | Member A (C ∘ v)}
  add_mem' := by
    intro x y hx hy c
    change ((C ∘ (x+y)) ∘ c) ⬝ᵥ cof (A.submatrix id c) = 0
    rw [show (C ∘ (x+y) : J → Poly σ K) ∘ c = ((C ∘ x) ∘ c) + ((C ∘ y) ∘ c)
      by funext; simp,add_dotProduct, hx c, hy c,zero_add]
  zero_mem' := by
    intro c
    simp [dotProduct]
  smul_mem' := by
    intro d x hx c
    rw [show (C ∘ (d • x) : J → Poly σ K) ∘ c = (C d : Poly σ K) • ((C ∘ x) ∘ c)
      by funext; simp,smul_dotProduct,hx c,smul_zero]

noncomputable def count (A : Table r J (Poly σ K)) := Module.finrank K (constants A)

theorem constant_iff (F : Type*) [Field F] [Algebra (Poly σ K) F]
    [IsFractionRing (Poly σ K) F] (big : Large A) (v : J → K) :
    v ∈ constants A ↔ (algebraMap (Poly σ K) F ∘ C ∘ v) ∈ Submodule.span F
      (Set.range (fun i => (A.map (algebraMap (Poly σ K) F)) i)) :=
  member_field F big

theorem independent (h : Large B) (w : s → J → K)
    (eq : ∀ i, B i.val = C ∘ w i) : LinearIndependent K w := by
  obtain ⟨j,hj⟩ := h
  have li := (linearIndependent_rows_of_det_ne_zero
    (show (B.submatrix id j).det ≠ 0 from hj)).comp (fun i : s => i.val) Subtype.val_injective
  rw [Fintype.linearIndependent_iff] at li ⊢
  intro g zero i
  have hit : ∑ l : s, (C (g l) : Poly σ K) • (B.submatrix id j) l.val = 0 := by
    funext y
    have e := congrArg (C : K →+* Poly σ K) (congrFun zero (j y))
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,map_sum,map_mul,
      map_zero,submatrix_apply,id_eq,eq,Function.comp_apply] using e
  exact C_injective σ K (by rw [li _ hit i,map_zero])

theorem Closed.basis (sat : Closed A s B) (big : Large A) (h : Frame A s B) :
    ∃ w : s → J → K, LinearIndependent K w ∧
      (∀ i, B i.val = C ∘ w i) ∧ constants A = Submodule.span K (Set.range w) := by
  choose w eq using fun i : s => h.fixed i.val i.property
  refine ⟨w,independent h.full w eq,eq,le_antisymm ?_ ?_⟩
  · intro v hv
    have mem := (h.sub.same big h.full).mp (show Member A (C ∘ v) from hv)
    obtain ⟨j,hj⟩ := h.full
    let d := fun i => minors (B.updateRow i (C ∘ v)) j
    have out : ∀ i ∈ (univ : Finset (Fin r)), i ∉ s → d i • B i = 0 := by
      intro i _ hi
      have z : d i = 0 := by
        by_contra ne
        exact sat (C ∘ v) ⟨v,rfl⟩ hv i hi ⟨j,ne⟩
      rw [z,zero_smul]
    apply descend v w hj (c := fun i : s => d i.val)
    simp_rw [← eq]
    rw [← sum_subtype s (fun _ => Iff.rfl) (fun i => d i • B i),sum_subset (subset_univ s) out]
    exact mem.expand j
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change Member A (C ∘ w i)
    rw [← eq]
    exact h.sub _

theorem Closed.count (sat : Closed A s B) (big : Large A) (h : Frame A s B) :
    WideMinors.count A = s.card := by
  obtain ⟨_,li,_,sp⟩ := sat.basis big h
  rw [WideMinors.count,sp,finrank_span_eq_card li, Fintype.card_coe]

end Mettapedia.Combinatorics.WitnessRigidity.WideMinors
