import Mettapedia.Combinatorics.WitnessRigidity.LadderOne

/-!
# A bipartite graph whose half-neighborhoods follow two chains
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Ladder
open Finset FiniteCoupling
open scoped Classical BigOperators

noncomputable section


abbrev Source := Word × Word
abbrev Level := Flags × Flags
abbrev Site := Bool × Fin 4

def near (i j : Fin 4) := i.val ≤ j.val + 1 ∧ j.val ≤ i.val + 1

def edge (i j : Site) := i.1 ≠ j.1 ∧ near i.2 j.2

theorem symmetric (i j : Site) : edge i j ↔ edge j i := by
  simp only [edge,near]
  tauto

theorem irreflexive (i : Site) : ¬edge i i := fun h => h.1 rfl

instance edgeDecidable (i j : Site) : Decidable (edge i j) := by
  unfold edge near
  infer_instance

theorem degree (i : Site) : (univ.filter (edge i)).card ≤ 3 := by
  revert i
  decide

def flag (a : Flags) (i : Fin 4) : Bool :=
  if i = 0 then a.1 else if i = 1 then a.2.1 else if i = 2 then a.2.2.1 else a.2.2.2

def lit (x : Source) (i : Site) :=
  flag (bits (if i.1 then x.2 else x.1)) i.2 = true

theorem half_edges (a b : Flags) :
    neighbors a ≤ idle b ↔
      ∀ i j, near i j → flag a i = true → flag b j ≠ true := by
  unfold near
  revert a b
  decide +kernel

def requests : Source → Level := Prod.map need need
def offers (z : Source) : Level := (offer z.2,offer z.1)

theorem bipartite (x z : Source) :
    requests x ≤ offers z ↔ ∀ i j, edge i j → lit x i → ¬ lit z j := by
  change (neighbors (bits x.1) ≤ idle (bits z.2) ∧ neighbors (bits x.2) ≤ idle (bits z.1)) ↔ _
  rw [half_edges,half_edges]
  constructor
  · rintro ⟨ha,hb⟩ ⟨i,r⟩ ⟨j,t⟩ ⟨hne,h⟩
    cases i <;> cases j
    · exact (hne rfl).elim
    · exact ha r t h
    · exact hb r t h
    exact (hne rfl).elim
  intro h
  exact ⟨fun i j he => h (false,i) (true,j) ⟨Bool.false_ne_true,he⟩,
    fun i j he => h (true,i) (false,j) ⟨Ne.symm Bool.false_ne_true,he⟩⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.Ladder
