import Mettapedia.Combinatorics.WitnessRigidity.BinaryRealizationExtension
import Mettapedia.Combinatorics.WitnessRigidity.DisjointCosetsBasis
import Mettapedia.Combinatorics.WitnessRigidity.KernelDerivativeRectangles

/-!
# The simultaneous maximum at a fixed constant row space

The zero space and every binary-generated space containing ones
are realized by disjoint rectangles as soon as the dimension fits
and there is a spare column.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BinaryRealization
open Finset Matrix MvPolynomial PrimitiveRows WideMinors LaminarMinors GenericCompletion ReachableRows
open scoped Classical

variable {r a : ℕ} {σ K J I : Type*}

variable [Field K] [Fintype J] {V : Submodule K (J → K)}

def Realizes (V : Submodule K (J → K)) (r : ℕ) :=
  ∃ U : Labels r J → Set (Fin r × J),
    Pairwise (fun i j => Disjoint (U i) (U j)) ∧ Laminar U ∧ Rectangles U ∧ Optimal V (board K U)

theorem realize_basis (wide : r < Fintype.card J) (room : a ≤ r)
    (B : Table a J K) (bits : ∀ i, binary (B i)) (one : 0 < a → ∃ i, B i = 1)
    (sp : Submodule.span K (Set.range fun i => B i) = V)
    (dim : Module.finrank K V = a) : Realizes V r := by
  obtain ⟨s,D,e,h,eq,_⟩ := place room B bits one
  have large : Large B := by
    rw [large_iff_rank,rank_eq_finrank_span_row]
    exact (congrArg (fun S : Submodule K (J → K) => Module.finrank K S) sp).trans dim
  have big := extend_large wide.le e B eq large
  have rows : (fun i : s => D i.val) = (fun i => B i) ∘ e := funext eq
  have opt := h.optimal wide big
  rw [rows,e.surjective.range_comp,sp] at opt
  exact ⟨tiles s D,apart s D,laminar s D,rectangles s D,opt⟩

theorem realize (wide : r < Fintype.card J) (room : Module.finrank K V ≤ r)
    (gen : V = Submodule.span K {v | v ∈ V ∧ binary v})
    (root : V = ⊥ ∨ 1 ∈ V) : Realizes V r := by
  rcases root with zero | one
  · subst V
    apply realize_basis wide (Nat.zero_le r) (0 : Table 0 J K)
    · exact fun i => Fin.elim0 i
    · simp
    · simp
    · simp
  have : Nonempty J := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt wide)
  obtain ⟨B,_,hit,bits,sp⟩ := DisjointCosets.choose_basis V rfl one gen
  exact realize_basis wide room B bits (fun _ => hit) sp rfl

variable [Fintype σ] {U : σ → Set (Fin r × J)}

theorem envelope (wide : r < Fintype.card J) (lam : Laminar U) (rect : Rectangles U)
    (big : Large (board K U))
    (root : constants (board K U) = ⊥ ∨ 1 ∈ constants (board K U)) :
    Realizes (constants (board K U)) r := by
  apply realize wide _ _ root
  · obtain ⟨s,T,h,sat⟩ := big.close
    change WideMinors.count (board K U) ≤ r
    rw [sat.count big h]
    simpa using card_le_univ s
  rw [← lam.transfer K] at big ⊢
  rw [chart_constants (lam.forest.chart K)]
  exact KernelDerivative.generators rect ((chart_large (lam.forest.chart K)).mp big)

end Mettapedia.Combinatorics.WitnessRigidity.BinaryRealization
