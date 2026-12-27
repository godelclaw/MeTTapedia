import Mettapedia.Combinatorics.WitnessRigidity.BinaryGridRank

/-!
# When a menu determines every function with the coordinate law
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BinaryGrid
open Finset DynamicCover Profile Priced SpokeFit MenuForce Matrix
open scoped Classical

variable {V K : Type*} [Field K] [Fintype V]

def Determines (K : Type*) [Field K] (P : (V → Colour) → Prop) :=
  ∀ f : (V → Colour) → K, On univ f → (∀ z, P z → f z = 0) → ∀ y, f y = 0

theorem interpolate (zero : (2:K) = 0) (c : (V → Bool) → K) :
    On univ (fun y => ∑ b, c b * axis K b y) := by
  refine ⟨?_,by simp⟩
  intro i hi y
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [← mul_add]
  exact congrArg _ ((mask zero (opposite b) univ).1 i hi y)

theorem determined (zero : (2:K) = 0) (P : (V → Colour) → Prop) :
    (table K (accept P)).rank = 2^Fintype.card V ↔ Determines K P := by
  constructor
  · intro eq f hf off y
    by_contra hy
    exact (strict zero hf hy off).ne eq
  intro complete
  have indep : LinearIndependent K (restriction K P).row := by
    rw [Fintype.linearIndependent_iff]
    intro c h b
    have off (z) (hz : P z) : ∑ i, c i * axis K i z = 0 := by
      have e := congrFun h z
      simpa [Matrix.row,Finset.sum_apply,restriction,hz] using e
    simpa [at_cube] using complete _ (interpolate zero c) off (cube b)
  rw [rank_eq zero,indep.rank_matrix,Fintype.card_fun,Fintype.card_bool]

theorem same (P : (V → Colour) → Prop) :
    Determines K P ↔ ∀ f g : (V → Colour) → K, On univ f → On univ g →
      (∀ z, P z → f z = g z) → f = g := by
  constructor
  · intro h f g hf hg agree
    funext y
    exact sub_eq_zero.mp (h _ (hf.sub hg) (fun z hz => sub_eq_zero.mpr (agree z hz)) y)
  intro h f hf off y
  have hz : On univ (fun _ : V → Colour => (0:K)) :=
    ⟨fun _ _ _ => (add_zero _).symm,by simp⟩
  exact congrFun (h f _ hf hz off) y

end Mettapedia.Combinatorics.WitnessRigidity.BinaryGrid
