import Mettapedia.Combinatorics.WitnessRigidity.BooleanSliceEasy
import Mettapedia.Combinatorics.WitnessRigidity.BooleanSliceRadius
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# The minimum layer for recognizing a single permutation cycle
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BooleanSlice
open Finset MvPolynomial
open scoped Classical

variable {V : Type*} {R : Type*} [CommRing R]

noncomputable section

variable {S T U : Set (MvPolynomial V R)} {f g : MvPolynomial V R} {n m k : ℕ}

variable [DecidableEq V] {t u : Finset V}

open SignedMarginal

variable [Fintype V] {F : Visible V}

open Equiv

variable {P : MvPolynomial (V × V) R} {A : Visible (V × V)}

def edges (σ : Perm V) := univ.image (fun i => (i,σ i))

theorem mem_edges (σ : Perm V) (i j : V) : (i,j) ∈ edges σ ↔ σ i = j := by
  simp [edges]

theorem flip (σ : Perm V) : edges σ = graph σ.symm := by
  ext ⟨i,j⟩
  rw [mem_edges,mem_graph,σ.symm_apply_eq,eq_comm]

theorem edges_injective : Function.Injective (edges (V := V)) := by
  intro σ τ h
  apply Equiv.ext
  intro i
  have hh := (mem_edges σ i (σ i)).mpr rfl
  rw [h,mem_edges] at hh
  exact hh.symm

def Cycle (s : Finset (V × V)) :=
  ∃ σ : Perm V, σ.IsCycleOn Set.univ ∧ edges σ = s

def accept (R : Type*) [CommRing R] (s : Finset (V × V)) : R := if Cycle s then 1 else 0

def hamiltonian (V R : Type*) [Fintype V] [DecidableEq V] [CommRing R] :
    MvPolynomial (V × V) R :=
  ∑ σ : Perm V with σ.IsCycleOn Set.univ, ∏ i : V, X (i,σ i)

theorem cycle_card {s : Finset (V × V)} (h : Cycle s) : s.card = Fintype.card V := by
  obtain ⟨σ,_,rfl⟩ := h
  rw [flip,card_graph]

theorem slice_cycle :
    slice (Fintype.card V) (accept R) = hamiltonian V R := by
  rw [slice,hamiltonian]
  simp only [accept,apply_ite C,map_one,map_zero,ite_mul,one_mul,zero_mul,← sum_filter]
  symm
  apply sum_bij (fun σ _ => edges σ)
  · intro σ h
    have hc : Cycle (edges σ) := ⟨σ,(mem_filter.mp h).2,rfl⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(cycle_card hc).symm⟩,hc⟩
  · intro σ _ τ _ e
    exact edges_injective e
  · intro s hs
    obtain ⟨σ,hσ,rfl⟩ := (mem_filter.mp hs).2
    exact ⟨σ,mem_filter.mpr ⟨mem_univ _,hσ⟩,rfl⟩
  intro σ _
  have hi : Function.Injective (fun i => (i,σ i)) := fun _ _ he => congrArg Prod.fst he
  exact (prod_image hi.injOn).symm

def Agrees (P : MvPolynomial (V × V) R) :=
  ∀ s : Finset (V × V), s.card ≤ Fintype.card V → eval (point R s) P = accept R s

theorem to_cycle (h : Agrees P) (hc : Cost P n) (ha : Lower A)
    (ht : Covers A (Fintype.card V) P) :
    Cost (hamiltonian V R) (price A (Fintype.card V) n) := by
  rw [← slice_cycle]
  apply transfer hc ha ht h
  intro s hs
  exact ite_eq_right (fun he => hs.ne (cycle_card he))

end

end Mettapedia.Combinatorics.WitnessRigidity.BooleanSlice
