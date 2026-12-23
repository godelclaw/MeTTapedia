import Mettapedia.Combinatorics.WitnessRigidity.LocalProbeMoves

/-!
# Connectivity of the sign centres
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.LocalProbe
open scoped Classical
open Finset Cross Cross.Ternary Turn
variable {I Y : Type*} [DecidableEq I] {x y : Word I} {i j : I}

theorem adjacent (f : Word I → F) (e : ∀ j y, signs y → f (act j y) = f y)
    (s : signs x) (t : signs y) (a : ∀ k, k ≠ i → x k = y k) : f x = f y := by
  obtain ⟨b,u,v⟩ := (by decide : ∀ z w : F × F, z.1+z.2 ≠ 0 → w.1+w.2 ≠ 0 →
    ∃ (b : Bool) (u : F), w = (if b then z+(z.1+z.2) • (0,1) else z) + u • (1,-1))
    (x i) (y i) (s i) (t i)
  let z := if b then act (i,true) x else x
  have g : signs z := by unfold z; split; exact stays _ s;exact s
  have h : y = rise z i u := by
    funext k
    by_cases q : k = i
    · subst k
      cases b <;> simpa [z,act,amount,axis,horizontal,upright,rise] using v
    cases b <;> simp [rise,z,act,axis,horizontal,upright,q,a k q]
  rw [h,adjust_first f e g]
  unfold z
  split
  · exact (e _ _ s).symm
  rfl

variable [Fintype I]

def sample (I : Type*) [DecidableEq I] [Fintype I] := (univ : Finset (Word I)).filter signs

theorem mem_sample : x ∈ sample I ↔ signs x := by
  exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩

theorem connected (f : Word I → F) (e : ∀ j y, signs y → f (act j y) = f y)
    (s : signs x) (t : signs y) : f x = f y := by
  suffices h : ∀ S : Finset I, ∀ z : Word I, signs z → (∀ k ∉ S, z k = y k) → f z = f y from
    h univ x s (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro z _ h
    exact congrArg f (funext fun k => h k (notMem_empty _))
  | @insert i S n ih =>
    intro z u h
    let w : Word I := fun j => if j = i then y j else z j
    have r : signs w := by
      intro j
      by_cases m : j = i
      · simpa [w,m] using t j
      simpa [w,m] using u j
    apply (adjacent f e u r (i := i) (fun k a => by simp [w,a])).trans
    apply ih w r
    intro k b
    by_cases l : k = i
    · simp [w,l]
    simpa [w,l] using h k (by simp [l,b])

theorem grid (I : Type*) [DecidableEq I] [Fintype I] :
    System (sample I) act amount := by
  refine ⟨fun i x h => mem_sample.mpr (stays i (mem_sample.mp h)),bij,?_,?_⟩
  · rintro ⟨i,b⟩ x h
    cases b
    · exact one_ne_zero
    exact mem_sample.mp h i
  intro f h x a y b
  exact connected f (fun j z s => h j z (mem_sample.mpr s)) (mem_sample.mp a) (mem_sample.mp b)

end Mettapedia.Combinatorics.WitnessRigidity.LocalProbe
