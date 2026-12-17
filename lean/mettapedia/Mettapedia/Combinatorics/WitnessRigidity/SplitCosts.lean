import Mettapedia.Combinatorics.WitnessRigidity.SplitDirections

/-!
# An improved estimate when cancellation is lost

A direction independent on both branches gives a pair of plane
bounds. A dependence on one branch makes an adjusted direction
vanish there, so it gets full order on the other.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Filtration

open Module

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x : Finset ι} {i : ι} {b : Bool} {m r : ℕ}
  {U V : Submodule F (Finset ι → F)} {S : Finset (Finset ι)}

theorem Linked.with_deeper (l : Linked f g i m) (hi : i ∉ Y) (p : Pivot f (insert i Y))
    (a : Direction f (insert i Y) g (insert i Y).card)
    (d : Direction f (insert i Y) h ((insert i Y).card+1)) :
    11 * 2^(insert i Y).card ≤ 4 * weight f := by
  by_cases z : pairing f (insert i Y) h h = 0
  · have := fewer p z
    have e := d.minimum
    rw [pow_succ] at e
    omega
  have many := dense (d.test d.linear) z
  have cap (b) : 11 * 2^Y.card ≤ 4 * weight (cut F i b f) := by
    refine transverse (branch_pivot p hi b) (l.branch a hi b)
      (branch_centered d.toCentered hi b) (l.test hi a b) ?_ ?_
    · funext y
      by_cases hy : y ⊆ Y
      · rw [branch_pair hi b hy,l.zero hi d]
        rfl
      exact face_zero_outside _ hy
    intro y hy
    rw [branch_pair hi b hy]
    exact many _ (by cases b <;> simp [hy,hy.trans (subset_insert i Y)])
  rw [← split i false f,card_insert_of_notMem hi,pow_succ]
  have := cap false
  have := cap (!false)
  omega

theorem Linked.independent (l : Linked f g i m) (b : Bool) (d : Vanishes (cut F i b f*h) m) :
    Independent (cut F i b f) h g := by
  intro c
  by_contra! e
  apply l.loss b
  rw [cut_mul]
  have eq : cut F i b f * g = fun x => (cut F i b f*h) x * c := by
    funext x
    by_cases fx : cut F i b f x = 0
    · simp [fx]
    rw [Pi.mul_apply,e x fx,Pi.mul_apply,mul_assoc]
  rw [eq]
  intro S hs
  unfold face
  rw [← sum_mul]
  exact (congrArg (· * c) (d S hs)).trans (zero_mul c)

theorem Linked.plane (l : Linked f g i (insert i Y).card) (hi : i ∉ Y)
    (p : Pivot f (insert i Y)) (a : Direction f (insert i Y) g (insert i Y).card)
    (d : Direction f (insert i Y) h (insert i Y).card) (ind : Independent f g h) :
    9 * 2^(insert i Y).card ≤ 4 * weight f := by
  by_cases both : ∀ b, Independent (cut F i b f) g h
  · have cap (b) : 9 * 2^Y.card ≤ 4 * weight (cut F i b f) := by
      have z := both b 0
      obtain ⟨x,hx,hz⟩ := z
      rw [mul_zero] at hz
      refine Filtration.plane (branch_pivot p hi b) (l.branch a hi b)
        ⟨branch_centered d.toCentered hi b,⟨x,hx,hz⟩,?_⟩ (both b) (l.test hi a b) (l.test hi d b)
      rw [← cut_mul]
      simpa only [card_insert_of_notMem hi,Nat.add_sub_cancel] using order d.depth i b
    rw [← split i false f,card_insert_of_notMem hi,pow_succ]
    have := cap false
    have := cap (!false)
    omega
  unfold Independent at both
  push Not at both
  obtain ⟨b,c,e⟩ := both
  have z : cut F i b (f * adjust h g c) = 0 := by
    rw [cut_mul]
    ext x
    by_cases nz : cut F i b f x = 0
    · simp [nz]
    simp [adjust,e x nz]
  have k := a.adjust d ind c
  have u : cut F i (!b) f * adjust h g c = f * adjust h g c := by
    rw [← cut_mul]
    exact fixed (LinearMap.mem_ker.mpr (by simpa using z))
  have dep : Vanishes (cut F i (!b) f * adjust h g c) (insert i Y).card := u.symm ▸ k.depth
  have t : Direction (cut F i (!b) f) Y (adjust h g c) (Y.card+1) :=
    ⟨branch_centered k.toCentered hi _,live_iff.mpr (u.symm ▸ live_iff.mp k.live),
      by rwa [card_insert_of_notMem hi] at dep⟩
  have v := deeper (branch_pivot p hi (!b)) t (l.branch a hi (!b)) (l.independent (!b) dep)
  have := Direction.constant (branch_pivot p hi b) (l.branch a hi b) (l.test hi a b)
  rw [← split i b f,card_insert_of_notMem hi,pow_succ]
  omega

end Filtration

end Mettapedia.Combinatorics.WitnessRigidity
