import Mettapedia.Combinatorics.WitnessRigidity.CycleMaskSmall

/-!
# Private cycle tests for the partition order
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.MaskUnique
open Finset OrderedBlocks BlockMobius Equiv CycleMask
open scoped Classical

variable {I : Type*} [DecidableEq I] [Fintype I]

noncomputable section

def orbit (b : Finset I) (σ : Perm I) :=
  stable σ b ∧ ∀ i ∈ b, ∀ j ∈ b, ∃ k : ℕ, (σ^k) i = j

def tours (p : Parts I) (σ : Perm I) :=
  σ.support = cover p ∧ ∀ b ∈ p, orbit b σ

variable {b : Finset I} {σ τ : Perm I}

omit [Fintype I] [DecidableEq I] in
theorem agree (h : orbit b σ) (a : ∀ i ∈ b, τ i = σ i) : orbit b τ := by
  refine ⟨fun i hi => by rw [a i hi]; exact h.1 i hi,?_⟩
  intro i hi j hj
  obtain ⟨k,e⟩ := h.2 i hi j hj
  have g : ∀ k : ℕ, (σ^k) i ∈ b ∧ (τ^k) i = (σ^k) i := by
    intro k
    induction k with
    | zero => simp [hi]
    | succ k ih =>
      rw [pow_succ',pow_succ',Perm.mul_apply,Perm.mul_apply,ih.2,a _ ih.1]
      exact ⟨h.1 _ ih.1,rfl⟩
  exact ⟨k,(g k).2.trans e⟩

theorem single (v : 2 ≤ b.card) : ∃ σ : Perm I, σ.support = b ∧ orbit b σ := by
  obtain ⟨σ,e,a⟩ := b.exists_cycleOn
  obtain ⟨x,hx,y,hy,d⟩ := one_lt_card.mp v
  have z : (b : Set I).Nontrivial := ⟨x,hx,y,hy,d⟩
  refine ⟨σ,Subset.antisymm a (fun i hi => Perm.mem_support.mpr (e.apply_ne z hi)),
    (fun i hi => e.apply_mem_iff.mpr hi),?_⟩
  intro i hi j hj
  obtain ⟨k,_,g⟩ := e.exists_pow_eq hi hj
  exact ⟨k,g⟩

theorem pointwise (h : σ.support = b) {i : I} (a : i ∉ b) : σ i = i := by
  by_contra v
  exact a (h ▸ Perm.mem_support.mpr v)

end

end Mettapedia.Combinatorics.WitnessRigidity.MaskUnique
