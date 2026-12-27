import Mettapedia.Combinatorics.WitnessRigidity.PrimitiveRowsPresentation

/-!
# Nonzero monomials as admissible denominators

Multiplication translates exponents. Every divisor of a nonzero
monomial has the same form, up to its nonzero coefficient.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.MonomialChart
open Finset Matrix MvPolynomial PrimitiveRows
open scoped Classical

variable {r : ℕ} {σ τ K R I : Type*}

variable [Field K]

def Single (p : Poly σ K) := ∃ (m : σ →₀ ℕ) (c : K), c ≠ 0 ∧ p = monomial m c

variable {p q : Poly σ K}

theorem Single.one : Single (1 : Poly σ K) :=
  ⟨0,1,one_ne_zero,by rw [← C_apply, C_1]⟩

theorem Single.var (e : σ) : Single (X e : Poly σ K) :=
  ⟨Finsupp.single e 1,1,one_ne_zero,rfl⟩

theorem Single.ne (h : Single p) : p ≠ 0 := by
  obtain ⟨_,_,ne,rfl⟩ := h
  exact mt monomial_eq_zero.mp ne

theorem Single.mul (hp : Single p) (hq : Single q) : Single (p*q) := by
  obtain ⟨m,c,hc,rfl⟩ := hp
  obtain ⟨n,d,hd,rfl⟩ := hq
  exact ⟨m+n,c*d,mul_ne_zero hc hd,monomial_mul_monomial⟩

theorem Single.prod {s : Finset I} {f : I → Poly σ K}
    (h : ∀ i ∈ s, Single (f i)) : Single (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty]; exact .one
  | @insert i s hi ih =>
    rw [prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun _ m => h _ (mem_insert_of_mem m))

theorem Single.of_dvd (hq : Single q) (div : p ∣ q) : Single p := by
  obtain ⟨n,d,hd,rfl⟩ := hq
  obtain ⟨m,c,_,dc,eq⟩ := (dvd_monomial_iff_exists hd).mp div
  exact ⟨m,c,ne_zero_of_dvd_ne_zero hd dc,eq⟩

theorem Single.subset (hp : Single p) (q : Poly σ K) :
    q.support.card ≤ (p*q).support.card := by
  obtain ⟨m,c,hc,rfl⟩ := hp
  apply card_le_card_of_injOn (fun n => m+n)
  · intro n hn
    change _ ∈ (monomial m c * q).support
    rw [mem_support_iff,coeff_monomial_mul]
    exact mul_ne_zero hc (mem_support_iff.mp hn)
  exact fun _ _ _ _ eq => add_left_cancel eq

theorem single_support (p : Poly σ K) (h : Single p) : p.support.card = 1 := by
  obtain ⟨m,c,hc,rfl⟩ := h
  simp [support_monomial,hc]

theorem Single.size (hp : Single p) (q : Poly σ K) :
    (p*q).support.card = q.support.card := by
  refine le_antisymm ?_ (hp.subset q)
  have le := (card_le_card (support_mul p q)).trans Finset.card_add_le
  rwa [single_support _ hp,one_mul] at le

end Mettapedia.Combinatorics.WitnessRigidity.MonomialChart
