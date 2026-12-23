import Mettapedia.Combinatorics.WitnessRigidity.PathRepairClock
import Mettapedia.Combinatorics.WitnessRigidity.DiagonalRepairHistory

/-!
# Agreement on the two shifts gives one signed count per layer
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.PathRepair
open Finset
open scoped Classical
open JointTest LayerTransport DiagonalRepair ObservationLaw
variable {n m k b h : ℕ} {u v : DiagonalRepair.State n} {x y : Clock}


structure Feasible (k : ℕ) (u : DiagonalRepair.State n) : Prop where
  left : ∀ z, 0 ≤ u.1 z ∧ u.1 z ≤ source n false z
  right : ∀ z, 0 ≤ u.2 z ∧ u.2 z ≤ source n true z
  fst : Counts (entries n*k) u.1
  snd : Counts (entries n*k) u.2
  first : Equal u.1 u.2 (shift 1) (shift 1)
  second : Equal u.1 u.2 (shift 2) (shift 2)

def Encodes (m : ℕ) (u : DiagonalRepair.State n) (x : Clock) :=
  ∀ (l : Level n) (a : Bool) (t : Fin 3), (m:ℝ) * change u.1 u.2 l a t =
    if a then -(x l.val:ℝ) else (x l.val:ℝ)

theorem Feasible.encode (hu : Feasible k u) : ∃ x, Encodes (entries n*k) u x := by
  have hf := two_shifts.mp ⟨hu.first,hu.second⟩
  have hh (l : Level n) : ∃ a : ℤ,
      (↑(entries n*k):ℝ)*change u.1 u.2 l false 0 = a := by
    obtain ⟨r,hr⟩ := hu.fst (l,false,0)
    obtain ⟨s,hs⟩ := hu.snd (l,false,0)
    refine ⟨r-s,?_⟩
    rw [change,mul_sub,hr,hs]
    push_cast
    rfl
  choose v hv using hh
  refine ⟨fun i => if h : i < n+1 then v ⟨i,h⟩ else 0,?_⟩
  intro l a t
  rw [hf]
  cases a <;> simp only [Bool.false_eq_true,↓reduceIte,mul_neg,hv,dite_eq_left l.isLt]

theorem Encodes.unique (hx : Encodes m u x) (hy : Encodes m u y) (i : ℕ) (hi : i ≤ n) :
    x i = y i := by
  let l : Level n := ⟨i,Nat.lt_succ_of_le hi⟩
  have he : (x i:ℝ) = y i := (hx l false 0).symm.trans (hy l false 0)
  exact_mod_cast he

end Mettapedia.Combinatorics.WitnessRigidity.PathRepair
