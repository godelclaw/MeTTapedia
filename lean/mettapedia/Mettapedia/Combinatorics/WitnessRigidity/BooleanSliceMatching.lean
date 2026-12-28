import Mathlib.Data.Fintype.Perm
import Mettapedia.Combinatorics.WitnessRigidity.BooleanSliceMinimum

/-!
# Minimum edge covers of a balanced bipartite graph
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

def Hits (s : Finset (V × V)) :=
  (∀ i, ∃ j, (i,j) ∈ s) ∧ (∀ j, ∃ i, (i,j) ∈ s)

def graph (σ : V → V) := univ.image (fun i => (σ i,i))

omit [DecidableEq V] [Fintype V] in
theorem inject_graph (σ : V → V) : Function.Injective (fun i => (σ i,i)) :=
  fun _ _ h => congrArg Prod.snd h

theorem mem_graph (σ : V → V) (i j : V) : (i,j) ∈ graph σ ↔ σ j = i := by
  simp [graph]

theorem card_graph (σ : V → V) : (graph σ).card = Fintype.card V := by
  rw [graph,card_image_of_injective _ (inject_graph σ),card_univ]

theorem graph_injective : Function.Injective (graph (V := V)) := by
  intro σ τ h
  funext i
  have hh := (mem_graph σ (σ i) i).mpr rfl
  rw [h,mem_graph] at hh
  exact hh.symm

theorem graph_hits (σ : Equiv.Perm V) : Hits (graph σ) :=
  ⟨fun i => let ⟨j,h⟩ := σ.surjective i; ⟨j,(mem_graph _ _ _).mpr h⟩,
    fun j => ⟨σ j,(mem_graph _ _ _).mpr rfl⟩⟩

theorem hits_size {s : Finset (V × V)} (h : Hits s) : Fintype.card V ≤ s.card := by
  choose σ hσ using h.2
  rw [← card_graph σ]
  apply card_le_card
  intro p hp
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp
  exact hσ i

theorem matching {s : Finset (V × V)} (h : Hits s) (hc : s.card ≤ Fintype.card V) :
    ∃ σ : Equiv.Perm V, graph σ = s := by
  choose σ hσ using h.2
  have he : graph σ = s := by
    refine eq_of_subset_of_card_le ?_ ((card_graph σ).symm ▸ hc)
    intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact hσ i
  have hs : Function.Surjective σ := by
    intro i
    obtain ⟨j,hj⟩ := h.1 i
    rw [← he,mem_graph] at hj
    exact ⟨j,hj⟩
  exact ⟨Equiv.ofBijective σ
    ((Fintype.bijective_iff_surjective_and_card σ).mpr ⟨hs,rfl⟩),he⟩

def test (R : Type*) [CommRing R] (s : Finset (V × V)) : R := if Hits s then 1 else 0

def permanent (V R : Type*) [Fintype V] [DecidableEq V] [CommRing R] : MvPolynomial (V × V) R :=
  ∑ σ : Equiv.Perm V, ∏ i : V, X (σ i,i)

theorem slice_permanent :
    slice (Fintype.card V) (test R) = permanent V R := by
  rw [slice,permanent]
  simp only [test,apply_ite C,map_one,map_zero,ite_mul,one_mul,zero_mul,← sum_filter]
  symm
  apply sum_bij (fun (σ : Equiv.Perm V) _ => graph σ)
  · intro σ _
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(card_graph _).symm⟩,graph_hits σ⟩
  · intro σ _ τ _ e
    exact Equiv.ext (congrFun (graph_injective e) ·)
  · intro s hs
    obtain ⟨ht,h⟩ := mem_filter.mp hs
    obtain ⟨σ,he⟩ := matching h (mem_filter.mp ht).2.ge
    exact ⟨σ,mem_univ _,he⟩
  intro σ _
  exact (prod_image (inject_graph σ).injOn).symm

end

end Mettapedia.Combinatorics.WitnessRigidity.BooleanSlice
