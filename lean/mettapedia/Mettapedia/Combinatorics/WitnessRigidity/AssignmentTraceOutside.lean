import Mettapedia.Combinatorics.WitnessRigidity.AssignmentTraceSum

/-!
# Every position outside a basis can be assigned to any free row
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AssignmentTrace
open Finset Matrix MvPolynomial PrimitiveRows WideMinors GenericCompletion
open scoped Classical

variable {r a : ℕ} {σ K J I : Type*}

variable [Field K] {s : Finset (Fin r)} {j : Fin r → J} {D : Table r J K} {B : Table r J (Poly σ K)}

theorem assign {x : Finset (Fin r)} (card : x.card = s.card) (free : FreeOn s D j x)
    {k : Fin r} (hk : k ∉ x) (i : ↥(sᶜ : Finset (Fin r))) :
    ∃ u ∈ good s D j, u i = k := by
  let l : ↥(xᶜ : Finset (Fin r)) := ⟨k,mem_compl.mpr hk⟩
  let e : Match s x := Fintype.equivOfCardEq (by
    rw [Fintype.card_coe,Fintype.card_coe,card_compl,card_compl,card])
  let e' := e.trans (Equiv.swap (e i) l)
  have eq : e' i = l := Equiv.swap_apply_left _ _
  refine ⟨fill e',mem_filter.mpr ⟨mem_univ _,?_⟩,congrArg Subtype.val eq⟩
  rwa [vacant_fill]

variable {p q : Fin r → J → σ →₀ ℕ} {T : Table r J (Poly σ K)}

theorem compare (f : Form s D B p) (g : Form s D T q) (hj : Function.Injective j)
    (size : (minors B j).support.card = (minors (hybrid s D) j).support.card)
    (eq : (minors T j).support = (minors B j).support) (e : σ)
    (le : (∀ i ∉ s, ∀ k, p i k e ≤ q i k e) ∨ (∀ i ∉ s, ∀ k, q i k e ≤ p i k e))
    {x : Finset (Fin r)} (card : x.card = s.card) (free : FreeOn s D j x)
    {k : Fin r} (hk : k ∉ x) {i : Fin r} (hi : i ∉ s) :
    p i (j k) e = q i (j k) e := by
  let t : ↥(sᶜ : Finset (Fin r)) := ⟨i,mem_compl.mpr hi⟩
  obtain ⟨u,hu,rfl⟩ := assign card free hk t
  rcases le with inc | dec
  · exact same f g hj size eq e inc u hu t
  have size' := (congrArg Finset.card eq).trans size
  exact (same g f hj size' eq.symm e dec u hu t).symm

end Mettapedia.Combinatorics.WitnessRigidity.AssignmentTrace
