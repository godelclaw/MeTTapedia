import Mettapedia.Combinatorics.WitnessRigidity.ClashSplit

/-!
# The middle difference is injective for any direct factorization
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Clash

open Lift

variable {X Y Z : Type*} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
  {A B : X → Y} {U V : Z → Y}

theorem Split.common (h : Split A B) (q : Quadratic A) (c : Complete A B) (y : X) :
    ∃ d, A d+B d = A y + A (-y) ∧ ∀ x, polar A d x = 0 := by
  obtain ⟨a,b,t,u,v,w,i⟩ := h.take c y
  obtain ⟨a',b',t',u',v',w',j⟩ := h.take c (-y)
  have e : a+a' = -(b+b') :=
    eq_neg_of_add_eq_zero_left (by rw [add_add_add_comm,i,j,add_neg_cancel])
  refine ⟨a+a',by rw [h.add,t,t',add_zero,add_zero,v,v'],fun x => ?_⟩
  obtain ⟨r,s,k,l,-,-,z⟩ := h.take c x
  have g : polar A (a+a') s = 0 := by rw [q.left,h.cross c t l,h.cross c t' l,add_zero]
  have f : polar A (a+a') r = 0 := by
    rw [e,symmetric,q.neg,q,h.cross c k u,h.cross c k u']
    simp
  rw [← z,q,f,g,add_zero]

omit [Module F X] [Module F Y] in
theorem Split.reflect (h : Split A B) (c : Complete A B) :
    Function.Injective (fun y => A y - B (-y)) := by
  intro u v e
  have g : A u + B (-v) = A v + B (-u) := sub_eq_sub_iff_add_eq_add.mp e
  obtain ⟨i,j⟩ := h.unique c g
  have t : A (-u) + B u = A (-v) + B v := by
    linear_combination (norm := abel) h.neg u - h.neg v - i + j
  have k := (h.unique c t).2
  exact h.inj (by dsimp; rw [i,k])

omit [Module F X] [Module F Y] in
theorem Split.change (h : Split A B) (c : Complete A B) (x y : X) :
    ∃ w, A w + B w = A x - B y := by
  obtain ⟨l,_,i,_,v,_,_⟩ := h.take c x
  obtain ⟨_,m,_,j,_,k,_⟩ := h.take c y
  exact ⟨l-m,by rw [sub_eq_add_neg,h.add,h.neg,i,v,j,k]; simp [sub_eq_add_neg]⟩

omit [Module F X] [Module F Y] in
theorem Split.middle [Finite X] (h : Split A B) (c : Complete A B) (y : X) :
    ∃ x, A x - B (-x) = A y + B y := by
  choose t g using fun x => h.change c x (-x)
  have f : Function.Injective t := fun a b e => h.reflect c (by dsimp; rw [← g,← g,e])
  obtain ⟨x,e⟩ := Finite.surjective_of_injective f y
  exact ⟨x,by rw [← g,e]⟩

end Clash
end Mettapedia.Combinatorics.WitnessRigidity
