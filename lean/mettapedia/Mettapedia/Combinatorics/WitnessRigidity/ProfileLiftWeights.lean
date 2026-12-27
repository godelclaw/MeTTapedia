import Mettapedia.Combinatorics.WitnessRigidity.ProfileLiftGirth

/-!
# Pulling back prices from the incoming labels
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ProfileLift
open Finset DynamicCover Profile ColourBias TreeBias BranchCount
open scoped Classical

variable {A R : Type} {n m : ℕ}

namespace Base

variable [DecidableEq A] (S : Base A) (T : Tree R (n+2))

def bill {K : Type*} [AddCommMonoid K] (p : A → Colour → K) (x : A) (s : Finset Colour) :=
  ∑ j ∈ s, p (S.step x j) j

def due {K : Type*} [AddCommMonoid K] (p : A → Colour → K) (x : A) (i : Colour) :=
  S.bill p x ((S.ports x).erase i)

noncomputable def weight (p : A → Colour → ℝ) (x y : A × R) :=
  p y.1 (Function.invFun (S.hop T y) x)

omit [DecidableEq A] in
theorem weight_in (p : A → Colour → ℝ) (x : A × R) (i : Colour) :
    S.weight T p (S.hop T x i) x = p x.1 i := by
  rw [weight,Function.leftInverse_invFun (S.unique T x) i]

omit [DecidableEq A] in
theorem weight_out (p : A → Colour → ℝ) (x : A × R) (i : Colour) :
    S.weight T p x (S.hop T x i) = p (S.step x.1 i) i := by
  have h := S.weight_in T p (S.hop T x i) i
  rw [S.twice] at h
  exact h

theorem charges (p : A → Colour → ℝ) (x : A × R) (s : Finset Colour) :
    ∑ y ∈ s.image (S.hop T x), S.weight T p x y = S.bill p x.1 s := by
  rw [sum_image (S.unique T x).injOn]
  exact sum_congr rfl fun i _ => S.weight_out T p x i

theorem total (p : A → Colour → ℝ) (x : A × R) :
    ∑ y ∈ (S.lift T).adj x, S.weight T p x y = S.bill p x.1 (S.ports x.1) :=
  S.charges T p x (S.ports x.1)

theorem forward (p : A → Colour → ℝ) (x : A × R) (i : Colour) :
    fee (S.lift T) (S.weight T p) (S.hop T x i) x = S.due p x.1 i := by
  rw [fee,S.following,S.charges]
  rfl

theorem beyond (p : A → Colour → ℝ) (x : A × R) (i : Colour) :
    fee (S.lift T) (S.weight T p) x (S.hop T x i) = S.due p (S.step x.1 i) i := by
  have h := S.forward T p (S.hop T x i) i
  rw [S.twice] at h
  exact h

end Base

end Mettapedia.Combinatorics.WitnessRigidity.ProfileLift
