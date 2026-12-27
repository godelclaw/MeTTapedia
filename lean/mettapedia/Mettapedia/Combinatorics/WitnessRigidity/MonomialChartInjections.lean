import Mettapedia.Combinatorics.WitnessRigidity.MonomialChartTransfer
import Mathlib.Data.Fintype.CardEmbedding

/-!
# Counting injections of nonconstant rows

The exponent of a product in the determinant formula depends only on
the columns assigned to the nonconstant rows. This works over any
field, even when some coefficients vanish.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.MonomialChart
open Finset Matrix MvPolynomial PrimitiveRows
open scoped Classical

variable {r : ℕ} {σ τ K R I : Type*}

variable [Field K]

theorem product_term (s : Finset I) (m : I → σ →₀ ℕ) (c : I → K) :
    ∏ i ∈ s, monomial (m i) (c i) = monomial (∑ i ∈ s, m i) (∏ i ∈ s, c i) := by
  induction s using Finset.induction_on with
  | empty => simp [← C_apply]
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi,prod_insert hi,ih,monomial_mul_monomial]

theorem injections (M : Matrix (Fin r) (Fin r) (Poly σ K))
    (s : Finset (Fin r)) (m : Fin r → Fin r → σ →₀ ℕ) (c : Fin r → Fin r → K)
    (form : ∀ i j, M i j = monomial (m i j) (c i j))
    (fixed : ∀ i ∈ s, ∀ j, m i j = 0) :
    M.det.support.card ≤ r.descFactorial (r - s.card) := by
  let t := sᶜ
  let weight := fun u : t ↪ Fin r => ∑ i : t, m i.val (u i)
  have incl : M.det.support ⊆ univ.image weight := by
    intro x hx
    rw [← det_transpose,det_apply'] at hx
    obtain ⟨p,_,hm⟩ := mem_biUnion.mp (support_sum hx)
    let u : t ↪ Fin r := ⟨fun i => p i.val,fun _ _ h => Subtype.ext (p.injective h)⟩
    refine mem_image.mpr ⟨u,mem_univ _,?_⟩
    have e : weight u = ∑ i, m i (p i) := by
      rw [← sum_subset (subset_univ t)
        (show ∀ i ∈ (univ : Finset (Fin r)), i ∉ t → m i (p i) = 0 from
          fun i _ out => fixed i (by simpa [t] using out) _)]
      exact (sum_subtype t (fun _ => Iff.rfl) (fun i => m i (p i))).symm
    rw [e]
    simp only [transpose_apply,form] at hm
    rw [product_term, ← map_intCast (C : K →+* Poly σ K), C_mul_monomial] at hm
    exact (mem_singleton.mp (support_monomial_subset hm)).symm
  have le := (card_le_card incl).trans card_image_le
  simpa only [card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
    Fintype.card_coe,t,card_compl] using le

theorem signed_size (n : ℕ) (p : Poly σ K) :
    ((-1)^n * p).support.card = p.support.card := by
  have h : Single ((-1 : Poly σ K)^n) := by
    refine ⟨0,(-1)^n,pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero),?_⟩
    simp [← C_apply]
  exact h.size p

end Mettapedia.Combinatorics.WitnessRigidity.MonomialChart
