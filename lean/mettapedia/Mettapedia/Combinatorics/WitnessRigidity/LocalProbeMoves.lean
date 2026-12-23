import Mettapedia.Combinatorics.WitnessRigidity.LocalProbeDensity
import Mettapedia.Combinatorics.WitnessRigidity.SignRankPairs

/-!
# Two moves per letter generate all sign centres
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.LocalProbe
open scoped Classical
open Finset Cross Cross.Ternary Turn
variable {I Y : Type*} [DecidableEq I] {x y : Word I} {i j : I}

def amount (j : I × Bool) (x : Word I) : F :=
  if j.2 then (x j.1).1 + (x j.1).2 else 1

def act (j : I × Bool) (x : Word I) : Word I :=
  x + amount j x • axis j.1 j.2

theorem stays (j : I × Bool) (s : signs x) : signs (act j x) := by
  obtain ⟨i,b⟩ := j
  cases b
  · simpa [act,amount,axis,rise] using rise_signs s i 1
  intro k
  by_cases n : k = i
  · subst k
    simpa [act,amount,axis,horizontal] using
      (by decide : ∀ z : F × F, z.1 + z.2 ≠ 0 →
        (z + (z.1+z.2) • (0,1) : F × F).1 + (z + (z.1+z.2) • (0,1) : F × F).2 ≠ 0)
          (x i) (s i)
  simpa [act,axis,horizontal,n] using s k

theorem reverse (i : I) (x : Word I) : act (i,true) (act (i,true) x) = x := by
  funext k
  by_cases n : k = i
  · subst k
    let f (z : F × F) := z + (z.1+z.2) • ((0,1) : F × F)
    simpa [act,amount,axis,horizontal,f] using (by decide : ∀ z, f (f z) = z) (x i)
  simp [act,axis,horizontal,n]

theorem bij (j : I × Bool) : Function.Injective (act j) := by
  obtain ⟨i,b⟩ := j
  cases b
  · intro x y g
    simp [act,amount] at g
    exact g
  exact (show Function.LeftInverse (act (i,true)) (act (i,true)) from reverse i).injective

theorem shift (i : I) (x : Word I) (t : F) :
    rise x i (t+1) = act (i,false) (rise x i t) := by
  simp [rise,act,axis,amount,add_smul,add_assoc]

theorem adjust_first (f : Word I → F) (e : ∀ j y, signs y → f (act j y) = f y)
    (s : signs x) (i : I) (t : F) : f (rise x i t) = f x := by
  have one : f (rise x i 1) = f x := by simpa [rise,act,amount,axis] using e (i,false) x s
  rcases (by decide : ∀ t : F, t = 0 ∨ t = 1 ∨ t = 1+1) t with rfl|rfl|rfl
  · simp [rise]
  · exact one
  rw [shift,e _ _ (rise_signs s _ _),one]

end Mettapedia.Combinatorics.WitnessRigidity.LocalProbe
