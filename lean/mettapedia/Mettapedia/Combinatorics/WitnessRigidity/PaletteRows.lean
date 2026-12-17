import Mettapedia.Combinatorics.WitnessRigidity.PaletteExtras

/-!
# The three remaining colors cannot meet all parallel classes with the required multiplicities
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Palette

open Lift

variable {Y : Type*} [AddCommGroup Y] {A : Set Y} {e : Three Y}
    {S : Simplex A 4}

theorem Covers.rich (c : Covers S e) (b : Blocks A) (w : Wide A) (i : Fin 4) :
    broad (recordRow e (S.r i)) := by
  obtain ⟨j,n⟩ := (show ∀ i : Fin 4, ∃ j, i ≠ j by decide) i
  have v : Varies A (S.r i) :=
    ⟨_,S.mem i,_,S.mem j,by simp [S.vertex,n]⟩
  have g {x : Y} (h : x ∈ A) (f : S.r i x = -1) : x ∈ extras e := by
    rcases c _ h with ⟨k,rfl⟩|t
    · rw [S.vertex] at f
      exfalso
      split at f <;> revert f <;> decide
    exact t
  constructor
  · obtain ⟨x,h,r⟩ := b _ (S.affine i) v (-1)
    exact record_seen (g h r) r
  obtain ⟨x,hx,y,hy,d,a,l⟩ := w _ (S.affine i) v
  rcases (show ∀ u : F, u ≠ 0 → u = 1 ∨ u = -1 by decide) _ a with f|f
  · left
    by_contra z
    have only {u} (h : u ∈ A) (r : S.r i u = 1) : u = S.x i := by
      rcases c _ h with ⟨k,rfl⟩|t
      · rw [S.vertex] at r
        split at r
        · exact congrArg S.x (by symm; assumption)
        simp at r
      exact False.elim (z (r ▸ extra_val (r := S.r i) t))
    exact d ((only hx f).trans (only hy (l.trans f)).symm)
  exact .inr (repeated _ (extras e) (g hx f) (g hy (l.trans f)) d f (l.trans f))

theorem Covers.separate (c : Covers S e) (w : Wide A) (i j : Fin 4) (n : i ≠ j) :
    recordRow e (S.r i) ≠ recordRow e (S.r j) := by
  intro t
  let r (x) := S.r i x - S.r j x
  have v : Varies A r :=
    ⟨_,S.mem i,_,S.mem j,by simp [r,S.vertex,n,Ne.symm n]; decide⟩
  have a : LinearPlus r := by
    intro x y
    unfold r
    rw [S.affine i,S.affine j]
    ring
  obtain ⟨x,hx,y,hy,d,g,l⟩ := w _ a v
  have k {u} (h : u ∈ A) (z : r u ≠ 0) : ∃ p, S.x p = u := by
    apply (c _ h).resolve_right
    intro b
    apply z
    simp only [recordRow,Prod.mk.injEq] at t
    simp only [extras,List.mem_cons,List.not_mem_nil,or_false] at b
    rcases b with rfl|rfl|rfl <;> simp [r,t]
  obtain ⟨p,rfl⟩ := k hx g
  obtain ⟨q,rfl⟩ := k hy (l ▸ g)
  apply d
  apply congrArg S.x
  simp only [r,S.vertex] at g l
  exact (show ∀ i j p q : Fin 4, i ≠ j →
    let f k := (if i = k then (1:F) else 0) - (if j = k then 1 else 0)
    f p ≠ 0 → f q = f p → p = q by decide) i j p q n g l

theorem Covers.compatible (c : Covers S e) (b : Blocks A) (w : Wide A)
    (i j : Fin 4) (n : i ≠ j) : together (recordRow e (S.r i)) (recordRow e (S.r j)) := by
  refine ⟨c.separate w i j n,?_⟩
  let r (x) := S.r i x + S.r j x
  obtain ⟨k,g,d⟩ := (show ∀ i j : Fin 4, ∃ k, i ≠ k ∧ j ≠ k by decide) i j
  have v : Varies A r :=
    ⟨_,S.mem i,_,S.mem k,by simp [r,S.vertex,g,d,Ne.symm n]⟩
  have a : LinearPlus r := by
    intro x y
    unfold r
    rw [S.affine i,S.affine j]
    ring
  obtain ⟨x,h,t⟩ := b _ a v (-1)
  rcases c _ h with ⟨l,rfl⟩|u
  · simp only [r,S.vertex] at t
    by_cases z : i = l
    · subst l; simp [Ne.symm n] at t; exfalso; revert t; decide
    simp [z] at t
    split at t <;> exfalso <;> revert t <;> decide
  exact record_seen (r := r) u t

theorem geometry (f : A.Finite) (b : Blocks A) (w : Wide A) (S : Simplex A 4) :
    8 ≤ A.ncard := by
  by_contra! h
  obtain ⟨e,c⟩ := cover_extra f (by omega) S
  let r := fun i => recordRow e (S.r i)
  have last : lastRow (r 0) (r 1) (r 2) = r 3 := by
    have d (y : Y) : 1 - S.r 0 y - S.r 1 y - S.r 2 y = S.r 3 y := by
      have u := S.total y
      simp only [Fin.sum_univ_four] at u
      linear_combination -u
    exact Prod.ext (d _) (Prod.ext (d _) (d _))
  have p := c.rich b w
  have t := c.compatible b w
  have k := planes (r 0) (p 0) (r 1) (p 1) (t 0 1 (by decide)) (r 2) (p 2)
    (t 0 2 (by decide)) (t 1 2 (by decide))
  dsimp only at k
  rw [last] at k
  exact k (p 3) (t 0 3 (by decide)) (t 1 3 (by decide)) (t 2 3 (by decide))

end Palette
end Mettapedia.Combinatorics.WitnessRigidity
