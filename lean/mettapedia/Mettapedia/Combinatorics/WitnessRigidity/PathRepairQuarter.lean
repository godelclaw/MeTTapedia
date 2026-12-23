import Mettapedia.Combinatorics.WitnessRigidity.PathRepairPrefix

/-!
# The four quarters of a doubling schedule
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.PathRepair
open Finset
open scoped Classical
variable {n b i : ℕ} {x y z : Clock}
variable {a c d j : ℤ}


def second (j u : ℤ) := if j = 0 then 0 else if j = 1 then u else if j = 2 then 1+u else 2

def quarter (j : ℤ) (x : Clock) := node (j/2) (second j (x 0)) j x

theorem standard (hx : Safe n b x) (hj : 0 ≤ j) (ht : j ≤ 3) :
    Safe (n+2) (b+1) (quarter j x) := by
  obtain ⟨hl,hu⟩ := hx.2.2
  have hb := hx.1
  unfold quarter second
  apply node_safe hx
  · omega
  all_goals split_ifs <;> omega

theorem second_tick (hx : Safe (n+2) b (node a c j x))
    (hy : Safe (n+2) b (node a d j x)) (he : d = c+1) :
    Advance (n+2) b (node a c j x) (node a d j x) := by
  apply middle hx hy he _ (by omega)
  rintro (_|_|i) hi
  · rfl
  · contradiction
  rfl

theorem later (hx : Safe (n+2) b (node a c j x)) (hy : Safe (n+2) b (node a c j y))
    (ht : Tick n x y) : Advance (n+2) b (node a c j x) (node a c j y) := by
  refine ⟨hx,hy,?_,fun h => False.elim (h rfl)⟩
  obtain ⟨i,hi,he,ha⟩ := ht
  refine ⟨i+2,by omega,?_,?_⟩
  · rw [node,node,he]
    omega
  rintro (_|_|k) hk hki
  · rfl
  · rfl
  rw [node,node,ha k (by omega) (by omega)]

end Mettapedia.Combinatorics.WitnessRigidity.PathRepair
