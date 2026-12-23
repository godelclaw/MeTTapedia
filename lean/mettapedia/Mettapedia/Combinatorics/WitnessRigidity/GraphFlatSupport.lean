import Mettapedia.Combinatorics.WitnessRigidity.GraphFlatBound

/-!
# A support test that survives arbitrary linear mixing of the horizontal first entries
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.GraphFlat
open scoped Classical
open Finset Module Cross Cross.Ternary
variable {I J Y : Type*} [AddCommGroup Y] [Module F Y]

abbrev Feedback (I J : Type*) := (Vec I × Vec J) →ₗ[F] Vec J

def good (D : Feedback I J) (t y : Vec I) (a : Vec J) :=
  (∀ i, t i = 0 → y i = 0) ∧ (∀ j, a j = 0 → 1 + D (y,a) j = 0)

def Separates (D : Feedback I J) (P : Vec I → Y) (M : Family I J Y) :=
  ∀ t y a, good D t y a → ∀ u b, obs P M t y a = obs P M t u b → good D t u b

variable {P : Vec I → Y} {M : Family I J Y} {D : Feedback I J} {t y : Vec I} {a : Vec J}

theorem shift (p : Separates D P M) (e : M t (y,a) = 0) {b : Vec J}
    (n : ∀ j, b j ≠ 0) : good D t y (b+a) := by
  apply p t 0 b ⟨fun _ _ => rfl,fun j z => (n j z).elim⟩
  have r : (y,b+a) = ((0,b) : Vec I × Vec J) + (y,a) := Prod.ext (zero_add _).symm rfl
  unfold obs
  rw [r,map_add,e,add_zero]

theorem symmetric (p : Separates D P M) (e : M t (y,a) = 0) {b : Vec J}
    (n : ∀ j, b j ≠ 0) (j : J) : (b+a) j ≠ 0 := by
  intro z
  have l := (shift p e n).2 j z
  have k : M t (-y,-a) = 0 := (map_neg (M t) (y,a)).trans (by rw [e,neg_zero])
  have w := (shift p k (b := -b) (fun i => neg_ne_zero.mpr (n i))).2 j (by
    rw [← neg_add,Pi.neg_apply,z,neg_zero])
  have r : (-y,-b + -a) = -((y,b+a) : Vec I × Vec J) := Prod.ext rfl (neg_add _ _).symm
  rw [r,map_neg,Pi.neg_apply] at w
  exact (by decide : ∀ u : F, 1 + u = 0 → 1 + -u = 0 → False) _ l w

theorem kernel (p : Separates D P M) : Kernel M := by
  intro t y a e
  constructor
  · funext j
    by_contra v
    exact symmetric p e (b := fun _ => -a j) (fun _ => neg_ne_zero.mpr v) j (neg_add_cancel _)
  exact (shift p e (b := fun _ => 1) (fun _ => one_ne_zero)).1

theorem source_good (D : Feedback I J) (x : Source I J) :
    good D (signsOf x.1.1) x.1.2 (signsOf x.2) := by
  have n : ∀ b, sign b ≠ 0 := by decide
  exact ⟨fun i e => (n (x.1.1 i) e).elim,fun j e => (n (x.2 j) e).elim⟩

end Mettapedia.Combinatorics.WitnessRigidity.GraphFlat
