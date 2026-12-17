import Mettapedia.Combinatorics.WitnessRigidity.BlockProduct

/-!
# One additional observation for each maximal outside subtree

Rows carrying a live outcome lie in the neutral slice.
If a required constant has no representative on that slice,
its witness pays for the newly tested control.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace DeMorgan

open Diagram

variable {T U : BlockTree} {D E : Diagram} {a b : Bool}
variable {X : Type*} {p : X → D.Out} {q : X → E.Out}
  {W U' : Set X} {A B C : Set (X → Bool)}
  {i : D.Live} {j : E.Live}

def output (E : Diagram) (x : E.Out) : Bool :=
  Sum.elim id (fun _ => false) (E.cut x)

theorem output_eq (t : Formula E) (z : E.c = 0) (x : E.Out) :
    E.cut x = .inl (output E x) := by
  unfold output
  cases E.cut x with
  | inl => rfl
  | inr i => exact (by have := t.positive.mp ⟨i⟩; omega : False).elim

theorem output_wire (t : Formula E) (z : E.c = 0) (n : E.n = 1) :
    Wire E (output E) := by
  cases t with
  | inner s => simp [inner] at z
  | outer s =>
    intro x y w
    change Bool at x y w
    cases s <;> cases x <;> cases y <;> cases w <;> rfl
  | node a d e =>
    have := d.nonempty
    have := e.nonempty
    simp only [node] at z n
    omega

theorem Controls.guard {G : Diagram} {r : X → G.Out} {c : X → Bool}
    (h : Controls D T p A) (t : Induces G T)
    (read : ∀ x y, D.cut (p x) = D.cut (p y) → c x = c y → G.cut (r x) = G.cut (r y))
    (l : D.Live → G.Live)
    (live : ∀ x i, G.cut (r x) = .inr (l i) → D.cut (p x) = .inr i ∧ c x = a)
    (keep : ∀ x b, c x = a → G.cut (r x) = .inl b → D.cut (p x) = .inl b) :
    Controls G T r (insert c A) := by
  obtain ⟨i,u⟩ := h.anchor
  refine ⟨t,fun x y e => read x y (h.read x y (fun f m => e f (.inr m))) (e _ (.inl rfl)),
    ⟨l i,?_⟩,?_⟩
  · intro x y hx hy
    obtain ⟨w,z⟩ := live x i hx
    obtain ⟨v,k⟩ := live y i hy
    rintro f (rfl|m)
    · exact z.trans k.symm
    exact u _ _ w v f m
  intro W full
  let S := {x | x ∈ W ∧ c x = a}
  have sub : S ⊆ W := fun _ hx => hx.1
  have act : RealizesLive D p S := by
    intro j
    obtain ⟨x,hx,e⟩ := full (l j)
    exact ⟨x,⟨hx,(live x _ e).2⟩,(live x _ e).1⟩
  obtain ⟨base,side⟩ := h.prices act
  refine ⟨base.mono (Set.subset_insert _ _) sub,?_⟩
  rintro b ⟨x,hx,e⟩
  by_cases y : c x = a
  · exact (side b ⟨x,⟨hx,y⟩,keep x _ y e⟩).mono (Set.subset_insert _ _) sub
  obtain ⟨v,hv,_⟩ := act i
  exact (base.gain (Set.subset_insert _ _) sub (f := c) (.inl rfl) hx (sub hv)
    (fun g => y (g.trans hv.2)) (fun _ k _ m => k.2.trans m.2.symm)).limit (T.gap b)

theorem Controls.left (h : Controls D T p A) (t : Formula E) (z : E.c = 0)
    (a : Bool) (q : X → E.Out) :
    Controls (node a D E) T (pairedOut a p q) (insert (output E ∘ q) A) := by
  apply h.guard (a := !a) (.left a h.tree t z) _ Sum.inl
  · intro x i k
    obtain ⟨l,r⟩ := (left_iff (x := D.cut (p x)) (y := E.cut (q x)) i).mp k
    rw [output_eq t z] at r
    exact ⟨l,Sum.inl.inj r⟩
  · intro x b n k
    change step a (D.cut (p x)) (E.cut (q x)) = _ at k
    change output E (q x) = _ at n
    rw [output_eq t z,n] at k
    cases e : D.cut (p x) with
    | inl c =>
      rw [e] at k
      cases a <;> cases c <;> cases b <;> first | rfl | cases k
    | inr i =>
      have u := (left_iff (a := a) (x := D.cut (p x)) (y := (.inl (!a) : Code E.Live)) i).mpr
        ⟨e,rfl⟩
      rw [k] at u
      contradiction
  intro x y d g
  exact congrArg₂ (step a) d ((output_eq t z (q x)).trans
    ((congrArg Sum.inl g).trans (output_eq t z (q y)).symm))

theorem Controls.right (h : Controls D T p A) (t : Formula E) (z : E.c = 0)
    (a : Bool) (q : X → E.Out) :
    Controls (node a E D) T (pairedOut a q p) (insert (output E ∘ q) A) := by
  apply h.guard (a := !a) (.right a t z h.tree) _ (fun i => .inr (.inl i))
  · intro x i k
    obtain ⟨l,r⟩ := (right_iff (x := E.cut (q x)) (y := D.cut (p x)) i).mp k
    rw [output_eq t z] at l
    exact ⟨r,Sum.inl.inj l⟩
  · intro x b n k
    change step a (E.cut (q x)) (D.cut (p x)) = _ at k
    change output E (q x) = _ at n
    rw [output_eq t z,n] at k
    cases e : D.cut (p x) with
    | inl c =>
      rw [e] at k
      cases a <;> cases c <;> cases b <;> first | rfl | cases k
    | inr i =>
      have u := (right_iff (a := a) (x := (.inl (!a) : Code E.Live)) (y := D.cut (p x)) i).mpr
        ⟨rfl,e⟩
      rw [k] at u
      contradiction
  intro x y d g
  exact congrArg₂ (step a) ((output_eq t z (q x)).trans
    ((congrArg Sum.inl g).trans (output_eq t z (q y)).symm)) d

end DeMorgan

end Mettapedia.Combinatorics.WitnessRigidity
