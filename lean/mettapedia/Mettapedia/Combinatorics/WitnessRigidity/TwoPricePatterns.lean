import Mettapedia.Combinatorics.WitnessRigidity.TwoPriceEstimate

/-!
# Partial list assignments with two ordered price levels
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TwoPrice
open Finset DynamicCover Profile ForestCut DistinctGraph MarkedLists MarkedTable MarkedWidth MarkedVolume Priced TaggedWitness
open scoped Classical

variable {V : Type} {E : V → V → Prop} {A s t : Finset V} {v : V}

structure Witness (E : V → V → Prop) (A s : Finset V) where
  I : Type
  fi : Fintype I
  price : I → Fin 2
  word : I → V → Colour
  lists : I → V → Colour × Bool
  valid : ∀ i, Valid A (lists i)
  proper : ∀ j, Legal E s (word j)
  diag : ∀ i j, price i ≤ price j → ((∀ v ∈ s, admits (lists i v) (word j v)) ↔ i = j)

attribute [instance] Witness.fi
def Witness.size (m : Witness E A s) := Fintype.card m.I

def tied (m : Minor E A s) : Witness E A s where
  I := m.I
  fi := m.fi
  price _ := 0
  word := m.word
  lists := m.lists
  valid := m.valid
  proper := m.proper
  diag i j _ := m.diag i j

variable [Fintype V]

theorem Witness.realize (m : Witness E A univ) :
    m.size ≤ best (Fin 2) (test A (Proper E)) univ := by
  let w := fun i => read A (m.lists i)
  have cut (i j) (le : m.price i ≤ m.price j) :
      test A (Proper E) (w i) (m.word j) ↔ i = j := by
    rw [test_iff,Accept,and_iff_right (m.proper j)]
    simp only [w,entry_read (m.valid i),m.diag i j le]
  apply best_iff.mpr
  apply Pattern.realize (c := m.price) (w := w) (x := m.word)
  refine ⟨?_,fun _ => mem_univ _,fun i => (cut i i le_rfl).mpr rfl,
    fun i j le => (cut i j le).mp⟩
  intro i j eq
  rcases le_total (m.price i) (m.price j) with le | le
  · apply (cut i j le).mp
    rw [eq]
    exact (cut j j le_rfl).mpr rfl
  apply ((cut j i le).mp _).symm
  rw [← eq]
  exact (cut i i le_rfl).mpr rfl

end Mettapedia.Combinatorics.WitnessRigidity.TwoPrice
