import Mettapedia.Combinatorics.WitnessRigidity.ClashDiagonal

/-!
# The opposite slices of a translated quadratic
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Clash

open Lift

variable {X Y Z : Type*} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
  {f : X → Y} {L : X →ₗ[F] Y} {U V : Z → Y}

def plus (f : X → Y) (L : X →ₗ[F] Y) (y : X) := f y + L y

def minus (f : X → Y) (L : X →ₗ[F] Y) (y : X) := -f (-y) - L y

theorem total (f : X → Y) (L : X →ₗ[F] Y) (y : X) :
    plus f L y + minus f L y = f y - f (-y) := by
  unfold plus minus
  abel

theorem split_of_injective (q : Quadratic f) (zero : f 0 = 0)
    (inj : Function.Injective (fun y => f y - f (-y))) (L : X →ₗ[F] Y) :
    Split (plus f L) (minus f L) := by
  refine ⟨by simp [plus,zero],by simp [minus,zero],?_,?_⟩
  · intro a b
    rw [total,total,total,neg_add,sum_value zero,sum_value zero,q.neg,symmetric (-a) b,q.neg,symmetric b a]
    abel
  · simpa only [total] using inj

theorem middle_value (f : X → Y) (L : X →ₗ[F] Y) (y : X) :
    plus f L y - minus f L (-y) = -f y := by
  rw [plus,minus,neg_neg,map_neg]
  exact (by abel : _ = f y + f y).trans (twice _)

end Clash
end Mettapedia.Combinatorics.WitnessRigidity
