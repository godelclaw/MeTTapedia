import Mettapedia.Combinatorics.WitnessRigidity.TreeTransportDistribution
import Mettapedia.Combinatorics.WitnessRigidity.TreeTransportBinary

/-!
# A sum can lose the evidence of a conflict

On four corners, add the three balanced binary partitions with a unit
cost on every unequal pair. Their sum is a discrete ultrametric.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.TreeTransport
open Finset JointTest
open scoped Classical


namespace SquareSum

abbrev X := Bool × Bool

def unit (x y : X) : ℝ := if x = y then 0 else 1

def tree (s : X → Bool) (x y : X) := unit x y + (if s x = s y then 0 else 1)

theorem tree_ultra (s : X → Bool) : Ultra (tree s) := by
  refine ⟨fun x => by simp [tree,unit],fun x y => by simp [tree,unit,eq_comm],?_⟩
  intro x y z
  rw [le_max_iff]
  unfold tree unit
  split_ifs <;> grind

def parity (x : X) := xor x.1 x.2

theorem sum_eq : tree Prod.fst + tree Prod.snd + tree parity = (5:ℝ) • unit := by
  ext ⟨x,y⟩ ⟨u,v⟩
  cases x <;> cases y <;> cases u <;> cases v <;> norm_num [tree,unit,parity]

theorem sum_ultra : Ultra (tree Prod.fst + tree Prod.snd + tree parity) := by
  rw [sum_eq]
  refine ⟨fun x => by simp [unit],fun x y => by simp [unit,eq_comm],?_⟩
  intro x y z
  rw [le_max_iff]
  simp only [Pi.smul_apply,smul_eq_mul,unit]
  split_ifs <;> grind

theorem obstructed : ¬ Four (tree Prod.fst + tree Prod.snd) := by
  intro h
  have hc := (four_add_iff (tree_ultra _).four (tree_ultra _).four).mp h
  exact hc (false,false) (false,true) (true,true) (true,false)
    (by norm_num [Prefers,tree,unit]) (by norm_num [Prefers,tree,unit])

end SquareSum


end Mettapedia.Combinatorics.WitnessRigidity.TreeTransport
