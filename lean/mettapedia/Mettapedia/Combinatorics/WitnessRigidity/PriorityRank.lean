import Mettapedia.Combinatorics.WitnessRigidity.PriorityCore

/-!
# Rank bounds for exact reporting under deletions

Each newly retained constraint has a private failure against
all earlier constraints in the same layer. The corresponding
certificates give a triangular matrix with nonzero diagonal.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Priority

variable {I X : Type*} [LinearOrder I] {B : I → X → Prop} {D E : Set X}
  {S T U A : Finset I} {x : X} {i j : I} {k m : ℕ}
variable {K : Type*} [Field K] {V : Submodule K (X → K)}

/-- Only one separating equation per failure is needed.
The choice can depend on the failing assignment. -/
def Certifies (V : Submodule K (X → K)) (B : I → X → Prop) (D : Set X) (S : Finset I) :=
  ∀ i ∈ S, ∀ x ∈ D, B i x → ∃ f ∈ V, f x ≠ 0 ∧ ∀ y ∈ D, ¬B i y → f y = 0

def Chain (B : I → X → Prop) (D : Set X) (U : Finset I) :=
  ∀ i ∈ U, ∃ x ∈ D, B i x ∧ ∀ j ∈ U, j < i → ¬ B j x

theorem First.earlier (h : First B S A x i) (hj : j ∈ S) (lt : j < i) (b : B j x) :
    j ∈ A ∧ First B S (A.erase j) x j := by
  refine ⟨by_contra (fun a => lt.not_ge (h.2.2.2 _ hj a b)),
    hj,notMem_erase _ _,b,?_⟩
  intro l hl keep bad
  by_cases e : l = j
  · exact e.ge
  exact lt.le.trans (h.2.2.2 l hl (fun a => keep (mem_erase.mpr ⟨e,a⟩)) bad)

theorem layer_chain :
    Chain B D (core B D (k+1) S \ core B D k S) := by
  intro i hi
  obtain ⟨x,hx,A,ha,g⟩ := mem_core.mp (mem_sdiff.mp hi).1
  refine ⟨x,hx,g.2.2.1,?_⟩
  intro j hj lt b
  obtain ⟨a,r⟩ := g.earlier (core_subset (mem_sdiff.mp hj).1) lt b
  exact (mem_sdiff.mp hj).2 (mem_core.mpr
    ⟨x,hx,A.erase j,(card_erase_lt_of_mem a).trans_le (Nat.le_of_lt_succ ha),r⟩)

theorem triangular [Fintype I] (u : I → V) (x : I → X)
    (diag : ∀ i, (u i).val (x i) ≠ 0) (zero : ∀ i j, j < i → (u j).val (x i) = 0) :
    LinearIndependent K u := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a eq
  by_contra! h
  let L := univ.filter (fun i => a i ≠ 0)
  have ne : L.Nonempty := by
    obtain ⟨i,hi⟩ := h
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let i := L.max' ne
  have v := congrArg (fun z : V => z.val (x i)) eq
  simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower,Submodule.coe_zero,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at v
  rw [sum_eq_single i] at v
  · exact mul_ne_zero (mem_filter.mp (L.max'_mem ne)).2 (diag i) v
  · intro j _ hj
    by_cases hz : a j = 0
    · rw [hz,zero_mul]
    have le : j ≤ i := L.le_max' j (mem_filter.mpr ⟨mem_univ _,hz⟩)
    rw [zero i j (le.lt_of_ne hj),mul_zero]
  · simp

theorem Chain.card [Module.Finite K V] (c : Chain B D U)
    (sub : U ⊆ S) (h : Certifies V B D S) :
    U.card ≤ Module.finrank K V := by
  choose x hx bad earlier using fun i : U => c i i.property
  choose f read hit z using fun i : U => h i (sub i.property) (x i) (hx i) (bad i)
  have indep := triangular (V := V) (fun i => ⟨f i,read i⟩) x hit
    (fun i j lt => z j _ (hx i) (earlier i j j.property lt))
  simpa using indep.fintype_card_le_finrank

theorem Certifies.bound [Module.Finite K V] (h : Certifies V B D S) (k : ℕ) :
    (core B D k S).card ≤ k * Module.finrank K V := by
  induction k with
  | zero =>
    have e : core B D 0 S = ∅ := by ext; simp [mem_core]
    simp [e]
  | succ k ih =>
    have sub : core B D k S ⊆ core B D (k+1) S :=
      core_mono (Set.Subset.refl _) (by omega)
    rw [← card_sdiff_add_card_eq_card sub,Nat.succ_mul,add_comm]
    exact Nat.add_le_add ih (layer_chain.card (sdiff_subset.trans core_subset) h)

end Priority

end Mettapedia.Combinatorics.WitnessRigidity
