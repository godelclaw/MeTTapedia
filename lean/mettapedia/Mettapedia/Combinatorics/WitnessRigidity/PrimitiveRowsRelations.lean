import Mettapedia.Combinatorics.WitnessRigidity.PrimitiveRowsMaximal
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Which constant rows can survive?

A maximal replacement remembers exactly the constant linear relations
among the cofactor entries. Extraction of one nonzero coefficient
suffices to descend the spanning equation to the base field.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrimitiveRows
open Finset Matrix MvPolynomial
open scoped Classical

variable {r : ℕ} {σ K R S : Type*}

variable [Field K] {A B : ArrayM r (Poly σ K)} {s : Finset (Fin r)}

def relations (A : ArrayM r (Poly σ K)) : Submodule K (Row r K) where
  carrier := {v | (C ∘ v) ⬝ᵥ cof A = 0}
  add_mem' := by
    intro x y hx hy
    change (C ∘ (x+y)) ⬝ᵥ cof A = 0
    rw [show (C ∘ (x+y) : Row r (Poly σ K)) = (C ∘ x) + (C ∘ y) by ext; simp,
      add_dotProduct,hx,hy,zero_add]
  zero_mem' := by
    change (C ∘ (0 : Row r K)) ⬝ᵥ cof A = 0
    simp [dotProduct]
  smul_mem' := by
    intro c x h
    change (C ∘ (c • x)) ⬝ᵥ cof A = 0
    rw [show (C ∘ (c • x) : Row r (Poly σ K)) = (C c : Poly σ K) • (C ∘ x) by funext; simp,
      smul_dotProduct,h,smul_zero]

theorem kills_relation (big : Full A) (h : Kills B (cof A))
    {v : Row r K} (hv : v ∈ relations A) : (border B (C ∘ v)).det = 0 := by
  obtain ⟨j,hj⟩ := big
  have eq := h.identity (C ∘ v) (Pi.single j 1)
  change (C ∘ v) ⬝ᵥ cof A = 0 at hv
  rw [single_dotProduct,one_mul,hv,mul_zero] at eq
  rw [evaluate]
  exact (mul_eq_zero.mp eq).resolve_right hj

theorem Saturated.expansion (sat : Saturated A s B) (big : Full A) (h : Reduction A s B)
    {v : Row r K} (hv : v ∈ relations A) :
    ∃ (d : Poly σ K) (c : s → Poly σ K), d ≠ 0 ∧
      ∑ i : s, c i • B i.val = d • (C ∘ v) := by
  obtain ⟨j,hj⟩ := h.full
  let z : Row r (Poly σ K) := Pi.single j (1 : Poly σ K)
  let c := fun i : Fin r => (border (B.updateRow i (C ∘ v)) z).det
  refine ⟨cof B j, fun i => c i.val, hj, ?_⟩
  have e := row_expansion (border B z) (C ∘ v)
  rw [Fin.sum_univ_succ, update_zero, kills_relation big h.kills hv, zero_smul, zero_add,
    show (border B z).det = cof B j from read_cof _ _] at e
  simp only [border_update, border_succ] at e
  have out : ∀ i ∈ (univ : Finset (Fin r)), i ∉ s → c i • B i = 0 := by
    intro i _ hi
    have zero : c i = 0 := by
      by_contra ne
      exact sat (C ∘ v) ⟨v,rfl⟩ hv i hi (full_of_border _ ne)
    rw [zero,zero_smul]
  rw [← sum_subtype s (fun _ => Iff.rfl) (fun i => c i • B i), sum_subset (subset_univ s) out]
  exact e

theorem descend {I J : Type*} [Fintype I] (v : J → K) (w : I → J → K)
    {d : Poly σ K} (hd : d ≠ 0) {c : I → Poly σ K}
    (eq : ∑ i, c i • (C ∘ w i : J → (Poly σ K)) = d • (C ∘ v : J → (Poly σ K))) :
    v ∈ Submodule.span K (Set.range w) := by
  obtain ⟨m,hm⟩ := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hd)
  have ne := mem_support_iff.mp hm
  have e : ∑ i, (c i).coeff m • w i = d.coeff m • v := by
    ext j
    have q := congrArg (fun p : Poly σ K => p.coeff m) (congrFun eq j)
    simp only [Finset.sum_apply,Pi.smul_apply,Function.comp_apply,smul_eq_mul,coeff_sum] at q ⊢
    simpa only [mul_comm _ (C _),coeff_C_mul, mul_comm (v j),mul_comm (w _ _)] using q
  have mem := (Submodule.mem_span_range_iff_exists_fun K).mpr ⟨_, e⟩
  simpa [smul_smul, ne] using (Submodule.span K (Set.range w)).smul_mem (d.coeff m)⁻¹ mem

end Mettapedia.Combinatorics.WitnessRigidity.PrimitiveRows
