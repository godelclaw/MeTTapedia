import MettapediaFourColor.LocalPortLevelingTags

/-!
# Suppressing two successive positions of a signed word
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Leveling
open Zigzag Rails

variable {I A : Type} [DecidableEq A] {l : List I} {i j : I}
  {tag : I → A} {d : A → F2}

theorem fuse_enough (e : EvenTags (i :: j :: l) tag)
    (s : Enough (i :: j :: l) tag d) (n : tag i ≠ tag j) :
    Enough l (glue (tag i) (tag j) ∘ tag) (fused (tag i) (tag j) d) := by
  intro z off
  by_cases a : z = tag i
  · subst z
    have u := e (tag i)
    have h : ∀ t ∈ l, tag t ≠ tag i := by
      intro t ht b
      exact off t ht (by simp [glue,b,n])
    rw [cons,cons,ite_eq_left rfl,ite_eq_right n.symm,unused h] at u
    simp at u
  by_cases b : z = tag j
  · simp [fused,b,n.symm]
  rw [fused,ite_eq_right a,ite_eq_right b]
  apply s
  intro t ht
  simp only [List.mem_cons] at ht
  rcases ht with rfl|rfl|ht
  · exact Ne.symm a
  · exact Ne.symm b
  intro eq
  exact off t ht (by simp [glue,eq,b])

theorem equal_tail (e : EvenTags (i :: j :: l) tag) (n : tag i = tag j) :
    EvenTags l tag := by
  intro z
  have t := e z
  rw [cons,cons,n] at t
  exact (by decide +kernel : ∀ p q : F2, p + (p + q) = 0 → q = 0) _ _ t

theorem equal_enough (s : Enough (i :: j :: l) tag d) (n : tag i = tag j) :
    Enough l tag (fun z => if z = tag i then 0 else d z) := by
  intro z h
  dsimp only
  split
  · rfl
  rename_i a
  exact s z (by simpa [← n,Ne.symm a] using h)

def sign (x : F2) : ℤ := if x = 0 then 1 else -1

def bounded (l : List I) (f : I → F2) (z : ℤ) :=
  ∀ n : ℕ, -1 ≤ z + ((l.take n).map (fun i => sign (f i))).sum ∧
    z + ((l.take n).map (fun i => sign (f i))).sum ≤ 3

theorem extend_bounds {f : I → F2} {z : ℤ} (init : z = 0 ∨ z = 2)
    (h : bounded l f (z + (sign (f i) + sign (f j)))) :
    bounded (i :: j :: l) f z := by
  rintro (_|(_|k))
  · simp; omega
  · simp [sign]; split <;> omega
  rw [List.take_succ_cons,List.take_succ_cons]
  simpa only [List.map_cons,List.sum_cons,add_assoc] using h k

theorem bounded_congr {f t : I → F2} {z : ℤ}
    (h : bounded l f z) (e : ∀ u ∈ l, t u = f u) : bounded l t z := by
  intro k
  have m : (l.take k).map (fun i => sign (t i)) = (l.take k).map (fun i => sign (f i)) :=
    List.map_congr_left fun i h => congrArg sign (e _ (List.mem_of_mem_take h))
  rw [m]; exact h k

end Leveling

end
end FourColor.Augment.Local.Port.Height
