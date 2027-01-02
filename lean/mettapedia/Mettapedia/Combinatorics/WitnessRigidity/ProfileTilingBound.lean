import Mettapedia.Combinatorics.WitnessRigidity.ProfileTilingBalance
import Mettapedia.Combinatorics.WitnessRigidity.ProfileTilingCapacity

/-!
# The seven tests rule out a normalized total of 2048

The first bound concerns the explicit finite system in 352 real
variables. The second gives a sufficient condition for applying it
to an arbitrary board.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ProfileTiling
open Finset FractionalSearch
open scoped Classical

noncomputable section

abbrev Orbit := Fin 352
abbrev Form := Fin 845
abbrev Template := Fin 7

def profile (j : Form) := hits 352 16 tag j
def mult (r : Template) (j : Form) := copies r.val j.val
def demandVector (i : Orbit) := target i.val

theorem certificate :
    Tiling profile mult demandVector (fun r => price r.val) (fun j => amount j.val) 604800 :=
  ⟨capacity,fun i => congrFun balance i⟩

theorem bound (u : Orbit → ℝ) (h : ∀ r, bill profile u (mult r) ≤ 1) :
    9 * (8192 * evaluate demandVector u) ≤ 18368 ∧ 8192 * evaluate demandVector u < 2048 := by
  have e := obstruction certificate u (fun _ => 1) h
  simp only [mul_one] at e
  rw [← Nat.cast_sum,cost] at e
  norm_num at e
  generalize evaluate demandVector u = x at e ⊢
  constructor <;> linarith only [e]

theorem transfer {B C G : Type*} [Fintype B] [Fintype C] [Fintype G] [Nonempty G]
    {id : B → Orbit} {legal : Finset B → Prop} {move : G → Equiv.Perm B}
    (a : Symmetry legal id move)
    (data : ∀ r, Panel legal id profile (mult r) C)
    (total : ∀ i, counts id univ i = 8192 * demandVector i)
    {s : B → ℝ} (h : Normal legal s) :
    9 * (∑ x, s x) ≤ 18368 ∧ (∑ x, s x) < 2048 :=
  below a data total certificate cost h

end

end Mettapedia.Combinatorics.WitnessRigidity.ProfileTiling
