import Mettapedia.Combinatorics.WitnessRigidity.PaletteBlind

/-!
# The two nonzero scalar values cannot both isolate outputs
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Palette

open Lift

variable {I J : Type*} {q : Input I → F} {R : J → Input I → F}

theorem Cut.opposite [DecidableEq I] (h : Cut q R) (b : Blind q) {x y : Vec I}
    (l : q (x,0) ≠ 0) (r : q (y,0) ≠ 0) (i : I) (n : x i ≠ 0) (e : x i + y i = 0) :
    False := by
  let v : Input I := (0,Pi.single i 1)
  have f (z : Vec I) (t : q (z,0) ≠ 0) (a : z i ≠ 0) (j : J) :
      R j ((z,0)+v) = R j (z,0) := by
    have d : Valid ((z,0)+v).1 ((z,0)+v).2 := by
      intro k u
      have m : k ≠ i := by rintro rfl; apply a; simpa [v] using u
      simp [v,m]
    rw [h.agree _ d (by rwa [b.move _ _ rfl]) j,h.agree _ (fun _ _ => rfl) t j]
  have g : y i ≠ 0 := by intro m; rw [m,add_zero] at e; contradiction
  let p : Input I := -((x,0)+(y,0))
  have a (j : J) : R j p = R j (p+v) := by
    have u := diff_affine (h.row j) v (x,0) (y,0)
    rw [f x l n j,f y r g j,sub_self,sub_self,add_zero,neg_zero] at u
    exact (sub_eq_zero.mp u).symm
  have t := h.separate p (p+v) (b.move p v rfl).symm a (by simp [Valid,p])
  have u := t i (by simpa [p,v] using congrArg Neg.neg e)
  simp [p,v] at u

theorem Cut.missing (h : Cut q R) (b : Blind q) (i : I) :
    ∃ c : F, c ≠ 0 ∧ ∀ x : Vec I, x i = c → q (x,0) = 0 := by
  classical
  by_contra! e
  obtain ⟨x,a,l⟩ := e 1 one_ne_zero
  obtain ⟨y,d,r⟩ := e (-1) (by decide)
  exact h.opposite b l r i (by rw [a]; decide) (by simp [a,d])

theorem cube (h : Quadratic q) (p u v w : Input I) :
    q (p+u+v+w) - q (p+u+v) - (q (p+u+w)-q (p+u)) -
      (q (p+v+w)-q (p+v)) + (q (p+w)-q p) = 0 := by
  rw [move_value h (p+u) v w,move_value h p v w]
  ring

theorem Cut.dark [Fintype I] (m : 3 ≤ Fintype.card I) (h : Cut q R) (b : Blind q)
    (p : Input I) : q p = 0 := by
  classical
  obtain ⟨t⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 3) ≤ Fintype.card I by simpa using m)
  choose c _ vanish using h.missing b
  let v (k : Fin 3) : Input I := (Pi.single (t k) (c (t k)-p.1 (t k)),0)
  have g (a : Input I) (k : Fin 3) (e : a.1 (t k) = c (t k)) : q a = 0 :=
    (b a).trans (vanish _ _ e)
  have a := cube h.quad p (v 0) (v 1) (v 2)
  have t01 : t 0 ≠ t 1 := t.injective.ne (by decide)
  have t02 : t 0 ≠ t 2 := t.injective.ne (by decide)
  have t12 : t 1 ≠ t 2 := t.injective.ne (by decide)
  have s (k : Fin 3) : q (p+v k) = 0 := g _ k (by simp [v])
  have d (k l : Fin 3) (n : t k ≠ t l) : q (p+v k+v l) = 0 := g _ k (by simp [v,n])
  rw [g (p+v 0+v 1+v 2) 0 (by simp [v,t01,t02]),d _ _ t01,d _ _ t02,d _ _ t12,
    s,s,s] at a
  simpa using a

/-- Neither nonzero value can occur together with the other if each
one separately determines the entire legal output. In fact the scalar
omits one of them on the whole input space. -/
theorem Cut.sparse [Fintype I] (m : 3 ≤ Fintype.card I) (h : Cut q R) :
    ∃ c, ∀ p : Input I, q p = 0 ∨ q p = c := by
  by_cases b : Straight q
  · exact ⟨0,fun p => .inl (h.dark m (h.blind m b) p)⟩
  unfold Straight at b
  push Not at b
  obtain ⟨v,z,a⟩ := b
  exact ⟨_,h.omits m z a⟩

end Palette
end Mettapedia.Combinatorics.WitnessRigidity
