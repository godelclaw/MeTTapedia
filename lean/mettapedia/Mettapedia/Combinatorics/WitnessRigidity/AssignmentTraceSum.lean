import Mettapedia.Combinatorics.WitnessRigidity.AssignmentTraceRead

/-!
# Equality conserves the sum of exponents

Every passing assignment contributes once. Comparing equal supports
under a monotone change therefore detects each changed cell.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AssignmentTrace
open Finset Matrix MvPolynomial PrimitiveRows WideMinors GenericCompletion
open scoped Classical

variable {r a : ℕ} {σ K J I : Type*}

variable [Field K] {s : Finset (Fin r)} {j : Fin r → J} {D : Table r J K} {B : Table r J (Poly σ K)}

structure Form (s : Finset (Fin r)) (D : Table r J K) (B : Table r J (Poly σ K))
    (p : Fin r → J → σ →₀ ℕ) : Prop where
  fixed : ∀ i : s, B i.val = C ∘ D i.val
  mono : ∀ i ∉ s, ∀ k, B i k = monomial (p i k) 1

variable {p q : Fin r → J → σ →₀ ℕ} {T : Table r J (Poly σ K)}

theorem Form.subset (f : Form s D B p) (hj : Function.Injective j) :
    (minors B j).support ⊆ (good s D j).image (load j p) := by
  let P := minors (hybrid s D) j
  have eq := congrArg (imageAt B) P.as_sum
  rw [map_sum,show imageAt B P = minors B j by
    rw [show P = _ from rfl,map_minors,AssignmentTrace.specialize f.fixed]] at eq
  intro l mem
  rw [eq] at mem
  obtain ⟨m,hm,hit⟩ := mem_biUnion.mp (support_sum mem)
  obtain ⟨u,hu,rfl⟩ := recover hj (show m ∈ (minors (hybrid s D) j).support from hm)
  rw [term s D j p f.mono] at hit
  exact mem_image.mpr ⟨u,hu,(mem_singleton.mp (support_monomial_subset hit)).symm⟩

theorem Form.total (f : Form s D B p) (hj : Function.Injective j)
    (size : (minors B j).support.card = (minors (hybrid s D) j).support.card) (e : σ) :
    ∑ m ∈ (minors B j).support, m e = ∑ u ∈ good s D j, load j p u e := by
  have h := size.trans (number s D hj).symm
  have eq := eq_of_subset_of_card_le (f.subset hj) (card_image_le.trans_eq h.symm)
  rw [eq,Finset.sum_image]
  rw [eq] at h
  exact card_image_iff.mp h

theorem same (f : Form s D B p) (g : Form s D T q) (hj : Function.Injective j)
    (size : (minors B j).support.card = (minors (hybrid s D) j).support.card)
    (eq : (minors T j).support = (minors B j).support) (e : σ)
    (le : ∀ i ∉ s, ∀ k, p i k e ≤ q i k e)
    (u : Places s) (hu : u ∈ good s D j) (i : ↥(sᶜ : Finset (Fin r))) :
    p i.val (j (u i)) e = q i.val (j (u i)) e := by
  have total := (f.total hj size e).symm.trans
    ((congrArg (fun t : Finset (σ →₀ ℕ) => ∑ m ∈ t, m e) eq.symm).trans
      (g.total hj ((congrArg Finset.card eq).trans size) e))
  simp only [load,Finsupp.finsetSum_apply] at total
  have monotone (v : Places s) (k : ↥(sᶜ : Finset (Fin r))) (_ : k ∈ univ) :
      p k.val (j (v k)) e ≤ q k.val (j (v k)) e :=
    le _ (mem_compl.mp k.property) _
  have each := (Finset.sum_eq_sum_iff_of_le
    (fun v _ => sum_le_sum (monotone v))).mp total u hu
  exact (Finset.sum_eq_sum_iff_of_le (monotone u)).mp each i (mem_univ i)

end Mettapedia.Combinatorics.WitnessRigidity.AssignmentTrace
