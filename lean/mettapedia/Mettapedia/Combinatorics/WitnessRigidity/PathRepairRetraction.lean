import Mettapedia.Combinatorics.WitnessRigidity.PathRepairDomination
import Mettapedia.Combinatorics.WitnessRigidity.PathRepairEndpoints

/-!
# A nonexpansive retraction onto a box of integer clocks
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.PathRepair
open Finset
open scoped Classical
open JointTest LayerTransport DiagonalRepair ObservationLaw
variable {n m k b h : ℕ} {u v : DiagonalRepair.State n} {x y : Clock}


def extract (m : ℕ) (u : DiagonalRepair.State n) : Clock := fun i =>
  if h : i ≤ n then
    ⌊(m:ℝ) * change u.1 u.2 ⟨i,Nat.lt_succ_of_le h⟩ false 0⌋ else 0

def normalize (k : ℕ) (u : DiagonalRepair.State n) :=
  realize n k (clip (extract (entries n*k) u))

theorem readable (hx : Encodes m u x) (i : ℕ) (hi : i ≤ n) : extract m u i = x i := by
  rw [extract,dite_eq_left hi,hx]
  simp

theorem Feasible.readout (hu : Feasible k u) :
    Encodes (entries n*k) u (extract (entries n*k) u) := by
  obtain ⟨x,hx⟩ := hu.encode
  intro l a t
  rw [readable hx _ (Nat.le_of_lt_succ l.isLt)]
  exact hx l a t

theorem realizes (h : ∀ i ≤ n, x i = y i) : realize n k x = realize n k y := by
  have he (a : Bool) : inventory (n := n) k x a = inventory k y a := by
    funext w
    simp only [inventory,stock,h 0 (Nat.zero_le _),h _ (Nat.le_of_lt_succ w.1.isLt)]
  exact Prod.ext (he _) (he _)

theorem retract (hk : 0 < k) (hx : Inside n k x) :
    normalize k (realize n k x) = realize n k x := by
  apply realizes
  intro i hi
  rw [clip,readable (reads n hk x) i hi,max_eq_right (hx i hi).1]

theorem normalization (hk : 0 < k) (hu : Feasible k u) :
    Feasible k (normalize k u) ∧ u ≤ normalize k u ∧
    normalize k (normalize k u) = normalize k u ∧
    (∀ z, discrepancy (entries n*k) (normalize k u) z ≤ discrepancy (entries n*k) u z) ∧
    (∀ v, Feasible k v → cost (entries n*k) (normalize k u) (normalize k v) ≤
      cost (entries n*k) u v) :=
  ⟨(inside hu hu.readout).valid hk,dominates hk hu hu.readout,retract hk (inside hu hu.readout),
    closer hk hu.readout,fun _ hv => contract hk hu.readout hv.readout⟩

end Mettapedia.Combinatorics.WitnessRigidity.PathRepair
