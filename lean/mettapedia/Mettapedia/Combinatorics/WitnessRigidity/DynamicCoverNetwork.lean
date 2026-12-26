import Mettapedia.Combinatorics.WitnessRigidity.DynamicCoverSplice
import Mathlib.Algebra.Group.Pi.Basic

/-!
# Subdivided graphs and independently shifted matched paths

Start with any list of ordered pairs of roots. Replace each pair by a
fresh common neighbour. To sample test worlds, colour the roots freely
and extend each pair by a rotation-equivariant rule. Each matching across
a cut supplies independent rotations that preserve this sample space.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.DynamicCover
open Finset Sum

structure Network (R B : Type*) where
  src : B → R
  dst : B → R

namespace Network
variable {R B : Type*} (G : Network R B)

/-- A bridge is a fresh vertex for every arc, including repetitions.
Edge orientation is immaterial to the colour constraints. -/
def edge : R ⊕ B → R ⊕ B → Prop
  | inl v, inr b => G.src b = v
  | inr b, inl v => G.dst b = v
  | _, _ => False

def middle (a b : Colour) : Colour := if b = a + 1 then a + 2 else a + 1

theorem middle_ne : ∀ a b, a ≠ middle a b ∧ middle a b ≠ b := by decide

theorem rotate_middle : ∀ a b s, middle (a+s) (b+s) = middle a b + s := by decide

def paint (x : R → Colour) : R ⊕ B → Colour
  | inl v => x v
  | inr b => middle (x (G.src b)) (x (G.dst b))

theorem proper (x : R → Colour) : Proper G.edge (G.paint x) := by
  rintro (v|b) (w|c) e
  · contradiction
  · change G.src c = v at e
    subst v
    exact (middle_ne _ _).1
  · change G.dst b = w at e
    subst w
    exact (middle_ne _ _).2
  · contradiction

/-- Only one bit per root is used to measure a cut. -/
def marked (mask : Bits (R ⊕ B)) (v : R) := mask (inl v, 0)

structure Crossing (mask : Bits (R ⊕ B)) (m : ℕ) where
  arc : Fin m → B
  src_inj : Function.Injective (G.src ∘ arc)
  dst_inj : Function.Injective (G.dst ∘ arc)
  first : ∀ i, marked mask (G.src (arc i)) = true
  last : ∀ i, marked mask (G.dst (arc i)) = false

namespace Crossing
variable {G} {mask : Bits (R ⊕ B)} {m : ℕ} (T : G.Crossing mask m)

noncomputable def offset (s : Fin m → Colour) (v : R) :=
  if marked mask v then Function.extend (G.src ∘ T.arc) s (fun _ => 0) v
  else Function.extend (G.dst ∘ T.arc) s (fun _ => 0) v

theorem offset_src (s : Fin m → Colour) (i : Fin m) :
    T.offset s (G.src (T.arc i)) = s i := by
  rw [offset, ite_eq_left (T.first i)]
  exact T.src_inj.extend_apply s _ i

theorem offset_dst (s : Fin m → Colour) (i : Fin m) :
    T.offset s (G.dst (T.arc i)) = s i := by
  rw [offset, T.last i, ite_eq_right (by decide)]
  exact T.dst_inj.extend_apply s _ i

noncomputable def turn (s : Fin m → Colour) : (R → Colour) ≃ (R → Colour) where
  toFun x v := x v + T.offset s v
  invFun x v := x v - T.offset s v
  left_inv _ := funext fun _ => add_sub_cancel_right _ _
  right_inv _ := funext fun _ => sub_add_cancel _ _

theorem rotates (s : Fin m → Colour) (x : R → Colour) (i : Fin m) {z : R ⊕ B}
    (loc : z = inl (G.src (T.arc i)) ∨ z = inr (T.arc i) ∨ z = inl (G.dst (T.arc i))) :
    G.paint (T.turn s x) z = G.paint x z + s i := by
  rcases loc with rfl | rfl | rfl <;>
    simp [paint, turn, offset_src, offset_dst, rotate_middle]

include T in
theorem small [Fintype R] [DecidableEq R] (a : Bits (R ⊕ B)) :
    3^m * hits (fun x => Works G.edge mask a (G.paint x)) ≤
      Fintype.card (R → Colour) * 2^m := by
  apply forbidden (q := 2) T.turn
  intro x
  choose z c loc ban using fun i =>
    path_excludes (E := G.edge) (w := inr (T.arc i))
      (show G.edge (inl (G.src (T.arc i))) (inr (T.arc i)) from rfl)
      (show G.edge (inr (T.arc i)) (inl (G.dst (T.arc i))) from rfl)
      a (T.first i) (T.last i)
  refine ⟨fun i => c i - G.paint x (z i), fun s ok i e => ?_⟩
  apply ban i _ ok
  rw [T.rotates s x i (loc i), e, add_sub_cancel]

end Crossing
end Network

end Mettapedia.Combinatorics.WitnessRigidity.DynamicCover
