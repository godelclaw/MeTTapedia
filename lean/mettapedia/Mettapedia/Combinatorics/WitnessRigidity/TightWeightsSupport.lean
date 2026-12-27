import Mettapedia.Combinatorics.WitnessRigidity.MonomialChartInjections

/-!
# What equality in the injection bound forces

For each assignment to the nonconstant rows, equality requires a
distinct exponent and a completing permutation without a zero factor.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TightWeights
open Finset Matrix MvPolynomial PrimitiveRows MonomialChart
open scoped Classical

variable {r : ℕ} {σ K I J : Type*}

variable [Field K]

abbrev Square (r : ℕ) (σ K : Type*) [Field K] := Matrix (Fin r) (Fin r) (Poly σ K)

structure Terms (M : Square r σ K) (s : Finset (Fin r)) where
  power : Fin r → Fin r → σ →₀ ℕ
  scalar : Fin r → Fin r → K
  form : ∀ i j, M i j = monomial (power i j) (scalar i j)
  fixed : ∀ i ∈ s, ∀ j, power i j = 0

def Sharp (M : Square r σ K) (s : Finset (Fin r)) :=
  s.card.factorial * M.det.support.card = r.factorial

variable {M : Square r σ K} {s : Finset (Fin r)}

def assign (t : Finset (Fin r)) (p : Equiv.Perm (Fin r)) : t ↪ Fin r where
  toFun i := p i.val
  inj' _ _ eq := Subtype.ext (p.injective eq)

noncomputable def Terms.weight (h : Terms M s) (u : ↥(sᶜ : Finset (Fin r)) ↪ Fin r) :=
  ∑ i : ↥(sᶜ : Finset (Fin r)), h.power i.val (u i)

theorem Terms.total (h : Terms M s) (p : Equiv.Perm (Fin r)) :
    h.weight (assign sᶜ p) = ∑ i, h.power i (p i) := by
  let t := sᶜ
  rw [← sum_subset (subset_univ t)
    (show ∀ i ∈ (univ : Finset (Fin r)), i ∉ t → h.power i (p i) = 0 from
      fun i _ out => h.fixed i (by simpa [t] using out) _)]
  exact (sum_subtype t (fun _ => Iff.rfl) (fun i => h.power i (p i))).symm

theorem Terms.realized (h : Terms M s) {x : σ →₀ ℕ} (hx : x ∈ M.det.support) :
    ∃ p : Equiv.Perm (Fin r), h.weight (assign sᶜ p) = x ∧ ∀ i, M i (p i) ≠ 0 := by
  rw [← det_transpose,det_apply'] at hx
  obtain ⟨p,_,hm⟩ := mem_biUnion.mp (support_sum hx)
  simp only [transpose_apply] at hm
  refine ⟨p,?_,?_⟩
  · rw [h.total]
    simp only [h.form] at hm
    rw [product_term, ← map_intCast (C : K →+* Poly σ K), C_mul_monomial] at hm
    exact (mem_singleton.mp (support_monomial_subset hm)).symm
  · intro i zero
    have z : ∏ j, M j (p j) = 0 := prod_eq_zero (mem_univ i) zero
    simp [z] at hm

theorem Sharp.full (sharp : Sharp M s) (h : Terms M s) :
    M.det.support = univ.image h.weight ∧ Function.Injective h.weight := by
  have incl : M.det.support ⊆ univ.image h.weight := by
    intro x hx
    obtain ⟨p,w,_⟩ := h.realized hx
    exact mem_image.mpr ⟨_,mem_univ _,w⟩
  have le : s.card ≤ r := by simpa using card_le_univ s
  have count : M.det.support.card = (univ : Finset (↥(sᶜ : Finset (Fin r)) ↪ Fin r)).card := by
    rw [card_univ,Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_coe,card_compl,Fintype.card_fin]
    apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos s.card)
    have eq := Nat.factorial_mul_descFactorial (Nat.sub_le r s.card)
    rw [Nat.sub_sub_self le] at eq
    exact sharp.trans eq.symm
  have eq := eq_of_subset_of_card_le incl (card_image_le.trans count.ge)
  refine ⟨eq,fun _ _ same => card_image_iff.mp ?_ (mem_univ _) (mem_univ _) same⟩
  rw [← eq, count]

theorem Sharp.complete (sharp : Sharp M s) (h : Terms M s) (u : ↥(sᶜ : Finset (Fin r)) ↪ Fin r) :
    ∃ p : Equiv.Perm (Fin r), assign sᶜ p = u ∧ ∀ i, M i (p i) ≠ 0 := by
  obtain ⟨eq,inj⟩ := sharp.full h
  have mem : h.weight u ∈ M.det.support := eq.symm ▸ mem_image_of_mem _ (mem_univ u)
  obtain ⟨p,w,ne⟩ := h.realized mem
  exact ⟨p,inj w,ne⟩

end Mettapedia.Combinatorics.WitnessRigidity.TightWeights
