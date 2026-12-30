import Mettapedia.Combinatorics.WitnessRigidity.AnchorGraphFourier
import Mettapedia.Combinatorics.WitnessRigidity.AnchorGraphCycle

/-!
# Twenty changes and their integer weights
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorGraph
open Finset CrossRead PortLine TripleCNF SkipLaw
open scoped Classical

noncomputable section

open scoped BigOperators

namespace Eight

abbrev Move := Option (Site ⊕ Site ⊕ Fin 4)

def point (i : Site) : Plane := fun j => decide (i = j)

def bar (i : Site) := add (point i) (point (i+1))

def first (i : Fin 4) : Site := ⟨i.val,by omega⟩

def move : Move → Plane
  | none => origin _
  | some (.inl i) => bar i
  | some (.inr (.inl i)) => add (bar i) (bar (i+3))
  | some (.inr (.inr j)) => add (bar (first j)) (bar (first j+4))

def cost : Move → ℤ
  | none => 12
  | some (.inl _) => 3
  | some (.inr (.inl _)) => 2
  | some (.inr (.inr _)) => 1

theorem good : ∀ t, Good (move t) := by
  simp only [Option.forall,Sum.forall,Good]
  decide +kernel

theorem support (u v : Plane) (t : Move) (ht : move t = add u v) : Related u v := by
  rw [iff_good,← ht]
  exact good t

theorem total : ∑ t, cost t = 56 := by
  simp [Fintype.sum_option,Fintype.sum_sum_type,cost]

theorem mass : value move cost (origin Site) = 12 := by
  have hn : ∀ i, move (some i) ≠ origin Site := by
    simp only [Sum.forall,Ne,funext_iff]
    decide +kernel
  rw [value,Fintype.sum_option]
  simp [hn]
  rfl

theorem singleton (m : Plane) (i : Site) :
    walsh m (point i) = sign (m i) true := by
  unfold walsh
  rw [prod_eq_single_of_mem i (mem_univ i)]
  · simp [point]
  intro j _ hj
  simp [point,Ne.symm hj,sign]

def spin (m : Plane) (i : Site) := sign (m i) true * sign (m (i+1)) true

theorem pair_score (m : Plane) (i : Site) : walsh m (bar i) = spin m i := by
  simp [bar,walsh_add,singleton,spin]

end Eight

end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorGraph
