import Mettapedia.GraphTheory.Kempe.PairDecomposition
import Mettapedia.GraphTheory.FourColor.KempeChainCertificate

/-!
# Shared choices on whole current Kempe components

One Boolean choice belongs to each actual component of the selected colour
pair. All vertices of that component share the choice. The resulting
partial transposition is proper and, on a finite graph, has an ordinary
physical Kempe history. A phase may switch several components; it is not
asserted to be one elementary switch.
-/

namespace SimpleGraph.KempeComponentChoices

open Mettapedia.GraphTheory.FourColor.KempeChainCertificate

variable {V α : Type*} {G : SimpleGraph V}

/-- The union retains its original component identities and one shared
choice for every vertex of each component. -/
def selected (C : G.Coloring α) (a b : α)
    (bits : (C.bicoloredSubgraph a b).ConnectedComponent → Bool) : Set V :=
  {v | ∃ K, bits K = true ∧ v ∈ C.kempeComponentSet a b K}

theorem selected_active (C : G.Coloring α) (a b : α)
    (bits : (C.bicoloredSubgraph a b).ConnectedComponent → Bool)
    {v : V} (hv : v ∈ selected C a b bits) : C v = a ∨ C v = b := by
  obtain ⟨K,_,mem⟩ := hv
  exact C.mem_bicoloredSet_of_mem_kempeComponentSet mem

theorem selected_closed (C : G.Coloring α) (a b : α)
    (bits : (C.bicoloredSubgraph a b).ConnectedComponent → Bool)
    {u v : V} (hu : u ∈ selected C a b bits) (edge : G.Adj u v)
    (active : C v = a ∨ C v = b) : v ∈ selected C a b bits := by
  obtain ⟨K,bit,mem⟩ := hu
  exact ⟨K,bit,C.mem_kempeComponentSet_of_adj mem edge active⟩

theorem selected_component (C : G.Coloring α) (a b : α)
    (bits : (C.bicoloredSubgraph a b).ConnectedComponent → Bool)
    (K : (C.bicoloredSubgraph a b).ConnectedComponent) {v : V}
    (hv : v ∈ C.kempeComponentSet a b K) :
    v ∈ selected C a b bits ↔ bits K = true := by
  constructor
  · rintro ⟨L,bit,_,sameL⟩
    obtain ⟨_,sameK⟩ := hv
    have same : L = K := sameL.symm.trans sameK
    simpa only [same] using bit
  · intro bit
    exact ⟨K,bit,hv⟩

variable [DecidableEq α]

/-- Any shared component choice produces a proper colouring. -/
noncomputable def choose (C : G.Coloring α) (a b : α)
    (bits : (C.bicoloredSubgraph a b).ConnectedComponent → Bool) : G.Coloring α := by
  classical
  refine .mk (fun v => if v ∈ selected C a b bits then Equiv.swap a b (C v) else C v) ?_
  intro u v edge
  by_cases hu : u ∈ selected C a b bits
  · by_cases hv : v ∈ selected C a b bits
    · simpa only [ite_eq_left hu,ite_eq_left hv] using
        fun same => C.valid edge ((Equiv.swap a b).injective same)
    · have inactive : C v ≠ a ∧ C v ≠ b := by
        constructor <;> intro value
        · exact hv (selected_closed C a b bits hu edge (Or.inl value))
        · exact hv (selected_closed C a b bits hu edge (Or.inr value))
      have fixed := Equiv.swap_apply_of_ne_of_ne inactive.1 inactive.2
      simp only [ite_eq_left hu,ite_eq_right hv]
      exact fun same => C.valid edge ((Equiv.swap a b).injective (same.trans fixed.symm))
  · by_cases hv : v ∈ selected C a b bits
    · have inactive : C u ≠ a ∧ C u ≠ b := by
        constructor <;> intro value
        · exact hu (selected_closed C a b bits hv edge.symm (Or.inl value))
        · exact hu (selected_closed C a b bits hv edge.symm (Or.inr value))
      have fixed := Equiv.swap_apply_of_ne_of_ne inactive.1 inactive.2
      simp only [ite_eq_right hu,ite_eq_left hv]
      exact fun same => C.valid edge ((Equiv.swap a b).injective (fixed.trans same))
    · simpa only [ite_eq_right hu,ite_eq_right hv] using C.valid edge

open scoped Classical in
theorem apply (C : G.Coloring α) (a b : α)
    (bits : (C.bicoloredSubgraph a b).ConnectedComponent → Bool) (v : V) :
    choose C a b bits v =
      if v ∈ selected C a b bits then Equiv.swap a b (C v) else C v := rfl

/-- Every observed vertex of the component reads back the same Boolean. -/
theorem component_readback (C : G.Coloring α) (a b : α)
    (bits : (C.bicoloredSubgraph a b).ConnectedComponent → Bool)
    (K : (C.bicoloredSubgraph a b).ConnectedComponent) {v : V}
    (hv : v ∈ C.kempeComponentSet a b K) :
    choose C a b bits v = if bits K then Equiv.swap a b (C v) else C v := by
  rw [apply, selected_component C a b bits K hv]
  by_cases bit : bits K = true <;> simp [bit]

theorem pointwise (C : G.Coloring α) (a b : α)
    (bits : (C.bicoloredSubgraph a b).ConnectedComponent → Bool) :
    ∀ v, choose C a b bits v = C v ∨
      choose C a b bits v = Equiv.swap a b (C v) := by
  intro v
  rw [apply]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- The phase has a genuine history of ordinary component switches. The
history length and its cost are not identified with the number of phases. -/
theorem physical [Fintype V] (C : G.Coloring α) (a b : α)
    (bits : (C.bicoloredSubgraph a b).ConnectedComponent → Bool) :
    Nonempty (History C (choose C a b bits)) :=
  nonempty_history_iff.mpr
    (C.mem_kempeClosure_of_pointwise_swap (choose C a b bits) a b
      (pointwise C a b bits))

end SimpleGraph.KempeComponentChoices
