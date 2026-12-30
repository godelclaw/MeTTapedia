import MettapediaFourColor.HexTurnExterior
import MettapediaFourColor.HexTurnRooted

/-!
# Coordinated component switches with exact reconstruction
-/
namespace FourColor.HexTurn
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Finset
variable {V A I J : Type} {G : SimpleGraph V} {D : V → Prop}
  {l t : V → F2} {c : V → A} {a b : I → Fin 3 → V} {s : J → Fin 3 → V}

def switch (l t : V → F2) (c : V → A) (f g : A → F2) (x : V) : F2 :=
  t x + if l x = 0 then f (c x) else g (c x)

def Clear (G : SimpleGraph V) (D : V → Prop) (l t : V → F2) :=
  ∀ ⦃x y⦄, ¬ D x → ¬ D y → G.Adj x y → l x = l y → t x ≠ t y

theorem Exterior.switch_clear (e : Exterior G D l t c) (f g : A → F2) :
    Clear G D l (switch l t c f g) := by
  intro x y dx dy xy eq
  obtain ⟨cf,d⟩ := e dx dy xy eq
  simp only [switch,eq,cf,ne_eq,add_left_inj]
  exact d

theorem offset {w : I → Fin 3 → V} {k : I → Fin 3}
    [Fintype I] (s : Free univ (labels c w) k) (t : V → F2) (d : I → F2) :
    ∃ f : A → F2, ∀ v : V → F2, (∀ i j, v (w i j) = t (w i j) + f (c (w i j))) →
      ∀ i, gap (v ∘ w i) (k i) = d i := by
  obtain ⟨f,ok⟩ := s (fun i => d i + gap (t ∘ w i) (k i))
  refine ⟨f,?_⟩
  intro v eq i
  have add : gap (v ∘ w i) (k i) = eval (labels c w) f i (k i) +
      gap (t ∘ w i) (k i) := by
    simp only [eval,gap,labels, Function.comp_apply, eq]
    abel
  rw [add,ok _ (mem_univ _),add_assoc,zmod2_add_self,add_zero]

/-- At each rim choose two differences. The same choice of position
works for every list of requests, even if rims share vertices. -/
theorem Tiling.surjective [Fintype I] [Finite J] [DecidableEq A]
    (h : Tiling G D a b s) (e : Exterior G D l t c) (alt : Alternates D l a b)
    (ra : Room univ (pool (labels c a))) (rb : Room univ (pool (labels c b))) :
    ∃ k, Rooted k ∧ ∀ d e' : I → F2, ∃ f g : A → F2,
      let v := switch l t c f g
      Clear G D l v ∧ ∀ i, gap (v ∘ a i) (k i) = d i ∧ gap (v ∘ b i) (k i) = e' i := by
  obtain ⟨k,r,x,y⟩ := (h.closed e alt).both ra rb
  refine ⟨k,r,?_⟩
  intro d e'
  obtain ⟨f,fx⟩ := offset x t d
  obtain ⟨g,gy⟩ := offset y t e'
  exact ⟨f,g,e.switch_clear f g,fun i =>
    ⟨fx _ (fun j k => by simp [switch,(alt j k).2.2.1]) i,
     gy _ (fun j k => by simp [switch,(alt j k).2.2.2]) i⟩⟩

/-- The flips used above are exhaustive on the outside when the
labels there are precisely the components of each palette.
The hypothesis below states that information in terms of walking. -/
inductive Joined (G : SimpleGraph V) (D : V → Prop) (l : V → F2) : V → V → Prop
  | start {x} (h : ¬ D x) : Joined G D l x x
  | append {x y z} (p : Joined G D l x y) (d : ¬ D z) (e : G.Adj y z)
      (s : l y = l z) : Joined G D l x z

def Exact (G : SimpleGraph V) (D : V → Prop) (l : V → F2) (c : V → A) :=
  ∀ ⦃x y⦄, ¬ D x → ¬ D y → l x = l y → c x = c y → Joined G D l x y

theorem Joined.same {x y : V} {u : V → F2}
    (h : Joined G D l x y) (e : Clear G D l t) (p : Clear G D l u) :
    ¬ D y ∧ t x + u x = t y + u y := by
  induction h with
  | start d => exact ⟨d,rfl⟩
  | @append y z _ n a eq r =>
    have i := (f2_add_eq_one_iff_ne _ _).mpr (e r.1 n a eq)
    have j := (f2_add_eq_one_iff_ne _ _).mpr (p r.1 n a eq)
    refine ⟨n,r.2.trans ?_⟩
    apply add_right_cancel (b := t z + u z)
    rw [zmod2_add_self]
    calc
      _ = (t y + t z) + (u y + u z) := by abel
      _ = 0 := by rw [i,j,zmod2_add_self]

theorem Exterior.complete (e : Exterior G D l t c) (h : Exact G D l c)
    {u : V → F2} (p : Clear G D l u) :
    ∃ f g, ∀ x, ¬ D x → switch l t c f g x = u x := by
  have first : Clear G D l t := fun _ _ i j a b => (e i j a b).2
  have seq (r : F2) (q : A) : ∃ bit : F2,
      ∀ x, ¬ D x → l x = r → c x = q → bit = t x + u x := by
    by_cases ok : ∃ y, ¬ D y ∧ l y = r ∧ c y = q
    · obtain ⟨y,d,lr,cr⟩ := ok
      exact ⟨t y + u y,fun _ n l' c' =>
        ((h d n (lr.trans l'.symm) (cr.trans c'.symm)).same first p).2⟩
    exact ⟨0,fun x d lr cr => (ok ⟨x,d,lr,cr⟩).elim⟩
  choose v hit using seq
  refine ⟨v 0,v 1,?_⟩
  intro x d
  have eq : l x = 0 ∨ l x = 1 := (by decide : ∀ a : F2, a = 0 ∨ a = 1) _
  rcases eq with b|b <;> simp [switch,b,hit _ (c x) x d b rfl,← add_assoc]

end
end FourColor.HexTurn
