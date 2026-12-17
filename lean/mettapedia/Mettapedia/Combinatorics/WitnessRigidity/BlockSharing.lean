import Mettapedia.Combinatorics.WitnessRigidity.BlockRigidity

/-!
# Affine spanning of every transversal at minimum size

Every outside leaf is a map preserving the Boolean median.
Constants and negations also preserve it. Arbitrary sums of
single-bit readings can be tested on representatives alone.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace DeMorgan

open Diagram

variable {T U : BlockTree} {D E : Diagram} {a b : Bool}
variable {q : Bool → Prop} {R : D.Out → Prop} {S : E.Out → Prop}
variable {P : (node a D E).Out → Prop} {x : D.Out} {y : E.Out}
variable {f g : D.Out → Bool} {X A : Type*} [AddCommGroup A] {p : X → D.Out}

def middle (x y z : Bool) := if x = y then x else z

def Wire (D : Diagram) (f : D.Out → Bool) :=
  ∀ x y z, f (D.median x y z) = middle (f x) (f y) (f z)

theorem literal_wire (s : Bool) : Wire (outer s) id := fun _ _ _ => rfl

theorem fixed_wire (D : Diagram) (s : Bool) : Wire D (fun _ => s) := by
  simp [Wire,middle]

theorem Wire.negate (h : Wire D f) : Wire D (fun x => !f x) := by
  intro x y z
  dsimp only
  rw [h]
  cases f x <;> cases f y <;> cases f z <;> decide

theorem Wire.left (h : Wire D f) (a : Bool) (E : Diagram) :
    Wire (node a D E) (fun x => f x.1) := fun x y z => h x.1 y.1 z.1

theorem Wire.right (h : Wire D f) (a : Bool) (E : Diagram) :
    Wire (node a E D) (fun x => f x.2) := fun x y z => h x.2 y.2 z.2

theorem Wire.pairs (h : Wire D f) {x y z w} (r : EqualPairs D x y z w) :
    (f x = f z ∧ f y = f w) ∨ (f x = f w ∧ f y = f z) := by
  have law : ∀ i j k l : Bool,
      middle i j i = middle k l i → middle i j j = middle k l j →
      middle i j k = middle k l k → middle i j l = middle k l l →
      (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by decide
  have eq (t) : middle (f x) (f y) (f t) = middle (f z) (f w) (f t) := by
    rw [← h,← h,r t]
  exact law _ _ _ _ (eq x) (eq y) (eq z) (eq w)

def AdditiveRead (D : Diagram) (u : D.Out → A) :=
  ∀ x y z w, EqualPairs D x y z w → u x + u y = u z + u w

theorem Wire.reading (h : Wire D f) (v : Bool → A) :
    AdditiveRead D (fun x => v (f x)) := by
  intro x y z w r
  rcases h.pairs r with ⟨e,k⟩|⟨e,k⟩ <;> simp only [e,k,add_comm]

theorem AdditiveRead.complete {u v : D.Out → A}
    (h : AdditiveRead D u) (k : AdditiveRead D v) :
    Complete D (fun x => u x = v x) := by
  intro x y z w r a b c
  have eq := h x y z w r
  rw [a,b,c,k x y z w r] at eq
  exact (add_left_cancel eq).symm

theorem Wire.equal (h : Wire D f) (k : Wire D g) :
    Complete D (fun x => f x = g x) := by
  let v (b : Bool) : ℤ := if b then 1 else 0
  have eq (x) : v (f x) = v (g x) ↔ f x = g x := by
    cases f x <;> cases g x <;> decide
  simp_rw [← eq]
  exact (h.reading v).complete (k.reading v)

theorem Induces.wires (t : Induces D T) (eq : D.n = T.size + T.extra)
    (all : Function.Surjective (D.cut ∘ p)) (h : Wire D f) (k : Wire D g)
    (same : ∀ x, f (p x) = g (p x)) : f = g :=
  funext (t.lift eq all (h.equal k) same)

theorem Induces.span {I : Type*} [Fintype I] (t : Induces D T) (eq : D.n = T.size + T.extra)
    (all : Function.Surjective (D.cut ∘ p)) (u : I → D.Out → Bool) (h : ∀ i, Wire D (u i))
    (v : I → Bool → A) (c : A) (same : ∀ x, ∑ i, v i (u i (p x)) = c) :
    ∀ x, ∑ i, v i (u i x) = c := by
  have r : AdditiveRead D (fun x => ∑ i, v i (u i x)) := by
    intro x y z w l
    rw [← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl fun i _ => (h i).reading (v i) _ _ _ _ l
  exact t.lift eq all (r.complete (v := fun _ => c) (fun _ _ _ _ _ => rfl)) same

end DeMorgan

end Mettapedia.Combinatorics.WitnessRigidity
