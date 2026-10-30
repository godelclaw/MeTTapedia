import Mettapedia.GraphTheory.FourColor.PermutationFirstReturnRestriction

/-!
# First return commutes with supported right multiplication

A permutation supported on the marked darts changes only the starting
point of each return arc. The intervening unmarked arc is unchanged.
Consequently an edge presentation supported on a finite embedded submap
can be interpreted using its exact restricted vertex rotation.
-/

namespace FourColor.PermutationFirstReturnSupported

open Equiv Equiv.Perm
open Mettapedia.GraphTheory.FourColor
open PermutationFirstReturnRestriction GoertzelV24OrderedCutFaceReturnProfile
open GoertzelV24SeamFaceArc GoertzelV24BoundaryFaceReturnProfile

noncomputable section

variable {D : Type*} [Fintype D] [DecidableEq D]

theorem returnArc_mul (p t : Perm D) (hit : D → Prop)
    (outside : ∀ x, ¬ hit x → t x = x) (x y : D) (n : ℕ)
    (arc : ReturnArc p hit (t x) y n) : ReturnArc (p*t) hit x y n := by
  have powers (i : ℕ) (positive : 0 < i) (bound : i ≤ n) :
      ((p*t)^i) x = (p^i) (t x) := by
    induction i with
    | zero => omega
    | succ i ih =>
      by_cases zero : i = 0
      · subst i
        simp only [Nat.zero_add,pow_one,Perm.mul_apply]
      · have ipos : 0 < i := by omega
        have earlier := arc.2.2 i ipos (by omega)
        rw [pow_succ',Perm.mul_apply,Perm.mul_apply,ih ipos (by omega),outside _ earlier,
          ← Perm.mul_apply,← pow_succ']
  refine ⟨arc.1,?_,?_⟩
  · rw [powers n arc.1 le_rfl]
    exact arc.2.1
  · intro i positive bound
    rw [powers i positive (by omega)]
    exact arc.2.2 i positive bound

/-- The restricted edge permutation acts on the same literal marked darts.
No quotient of boundary colours or independently chosen marginals occurs. -/
theorem nextHit_mul (p t : Perm D) (hit : D → Prop)
    (preserves : ∀ x, hit (t x) ↔ hit x)
    (outside : ∀ x, ¬ hit x → t x = x) :
    nextHitPerm (p*t) hit = nextHitPerm p hit * t.subtypePerm preserves := by
  apply Equiv.ext
  intro x
  let z : {d // hit d} := t.subtypePerm preserves x
  let y := nextHitPerm p hit z
  let n := firstPositiveHitTime p hit z.val z.property
  have arc : ReturnArc p hit (t x.val) y.val n :=
    ⟨firstPositiveHitTime_pos p hit z.val z.property,rfl,
      fun i positive bound => not_hit_before_firstPositiveHitTime p hit z.val z.property
        positive bound⟩
  exact nextHit_eq_of_returnArc (p*t) hit x y
    (returnArc_mul p t hit outside x.val y.val n arc)

end
end FourColor.PermutationFirstReturnSupported
