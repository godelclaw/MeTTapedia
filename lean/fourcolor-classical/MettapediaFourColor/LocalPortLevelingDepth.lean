import MettapediaFourColor.LocalPortLevelingWeave

/-!
# A constant layer bound independent of the width
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Leveling
open Zigzag Rails

variable {l r : Ribbon} {n k : ℕ}

/-- Two tilings, three passes per tiling and an adjacent exchange per
inversion in a worst-case block. This is a sufficient bound only. -/
def depth : ℕ := 3 * Nat.choose 54 2 + 3 * Nat.choose 54 2

theorem route (u : Uniform l) (v : Uniform r) (p : l.Perm r)
    (wide : 10 ≤ r.length) : Plan depth l r := by
  by_cases small : r.length ≤ 54
  · have h : Rich r := by
      intro c
      have q := v r.length c
      rw [List.take_length] at q
      unfold error at q
      rw [← List.count_pos_iff]
      omega
    have t : Tile 54 l r := ⟨p,small,h⟩
    have q : Tiles 54 l r := by simpa using Tiles.next t .nil
    exact q.plan.pad (Nat.le_add_right ..)
  obtain ⟨t,a,b⟩ := weave [] [] l r [] u v p (.refl _) (by simp) (.inl rfl) (by omega)
  exact a.plan.then_do b.symm.plan

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {C : Frame G (Fin k)}

theorem cross_even (g : Geometry G) (start : Rails.Open C)
    (wide : 10 ≤ k) (tall : depth ≤ n) :
    ∃ w, Supplies C w ∧ Passage (2*n) (readBank w true) (readBank w false) := by
  let j := k - n % k
  obtain ⟨w,h,p,u,v⟩ := supply g start j
  have length : (readBank w false).length = k := List.length_ofFn
  have d := (route u v p (by rwa [List.length_rotate,length])).pad tall
  unfold Plan at d
  rw [← List.rotate_mod _ n,List.length_rotate,length,List.rotate_rotate,
    show j + n % k = k from Nat.sub_add_cancel (Nat.mod_lt n (by omega : 0 < k)).le,
    show (readBank w false).rotate k = readBank w false from
      (congrArg (readBank w false).rotate length.symm).trans (List.rotate_length _)] at d
  exact ⟨w,h,d⟩

theorem colour (g : Geometry G) (stack : Stack C n) (start : Rails.Open C)
    (wide : 10 ≤ k) (tall : 2 * depth ≤ n) : TaitColorable G := by
  have even {N : ℕ} {D : Frame G (Fin k)} (s : Stack D (2*N)) (o : Rails.Open D)
      (b : depth ≤ N) : TaitColorable G := by
    obtain ⟨w,h,p⟩ := cross_even g o wide b
    exact s.complete g h p
  by_cases h : n = 2 * (n / 2)
  · exact even (N := n / 2) (h ▸ stack : Stack C (2*(n/2))) start (by omega)
  cases stack with
  | last _ => have d : 1 ≤ depth := by decide +kernel
              omega
  | @step m D E b t =>
    obtain ⟨w,q⟩ := start
    obtain ⟨l,r⟩ := run (readBank w true)
    obtain ⟨u,e⟩ := chart (k := k) (r.perm.length_eq.symm.trans List.length_ofFn)
    rw [e] at r
    have div : m = 2 * (m / 2) := by omega
    apply even (N := m / 2) (D := E) _ ⟨_,b.supply g q r⟩ (by omega)
    rw [← div]
    exact t

end Leveling

end
end FourColor.Augment.Local.Port.Height
