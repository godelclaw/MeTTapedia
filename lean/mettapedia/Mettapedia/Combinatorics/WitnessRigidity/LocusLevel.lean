import Mettapedia.Combinatorics.WitnessRigidity.LocusPrice

/-!
# Local detection on a quadratic level set

Two points on the same level turn the quadratic part of their
difference into a linear reading based at the first point.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Locus
open scoped Classical
open Finset Module
variable {I X Z V Y : Type*} [AddCommGroup V] [Module F V] [AddCommGroup Y] [Module F Y]

abbrev Quad (V Y : Type*) [AddCommGroup V] [Module F V] [AddCommGroup Y] [Module F Y] :=
  V →ₗ[F] V →ₗ[F] Y

def value (o : Y) (L : V →ₗ[F] Y) (Q : Quad V Y) (u : V) := o + L u + Q u u

def slope (L : V →ₗ[F] Y) (Q : Quad V Y) (u : V) := L + Q u + Q.flip u

variable {o : Y} {L : V →ₗ[F] Y} {Q : Quad V Y} {u v : V}

theorem expand (o : Y) (L : V →ₗ[F] Y) (Q : Quad V Y) (u t : V) :
    value o L Q (u+t) = value o L Q u + slope L Q u t + Q t t := by
  simp only [value,slope,LinearMap.add_apply,LinearMap.flip_apply,map_add]
  abel

theorem on_level (a : value o L Q v = value o L Q u) :
    slope L Q u (v-u) + Q (v-u) (v-u) = 0 := by
  have e := expand o L Q u (v-u)
  rw [add_sub_cancel, a,add_assoc] at e
  exact (add_eq_left.mp e.symm)

theorem opposite (a : value o L Q v = value o L Q u)
    (b : Q (v-u) (v-u) = 0) : value o L Q (u-(v-u)) = value o L Q u := by
  have h := on_level a
  rw [b,add_zero] at h
  rw [sub_eq_add_neg,expand,map_neg,h,map_neg,map_neg,LinearMap.neg_apply,b]
  simp

/-- Only chords within a label are tested. The detecting map may depend
on the base point, and the number of readings may depend on the label. -/
def Detect (Q : Quad V Y) (u : X → V) (z : X → Z) (x : X) (r : ℕ) :=
  ∃ J : Y →ₗ[F] (Fin r → F), ∀ y, z y = z x →
    J (Q (u y - u x) (u y - u x)) = 0 → y = x

variable {p : X → I → F} {a : X → V} {z : X → Z} {x : X} {r : ℕ}

theorem Detect.isolate (h : Detect Q a z x r)
    (w : ∀ y, z y = z x → value o L Q (a y) = value o L Q (a x))
    (E : (I → F) →ₗ[F] V) (diff : ∀ y, z y = z x → a y - a x = E (p y - p x)) :
    Isolate p z x r := by
  obtain ⟨J,t⟩ := h
  refine ⟨J.comp ((slope L Q (a x)).comp E),fun y l e => t y l ?_⟩
  have b := congrArg J (on_level (w y l))
  rw [map_add,map_zero] at b
  rw [LinearMap.comp_apply,LinearMap.comp_apply,← diff y l] at e
  rwa [e,zero_add] at b

variable [Fintype I] [DecidableEq I] [Fintype X] [Fintype Z] {b : I → ℕ}

theorem Grid.level (g : Grid p b) (q : Z → ℕ)
    (w : ∀ x y, z y = z x → value o L Q (a y) = value o L Q (a x))
    (E : X → (I → F) →ₗ[F] V) (diff : ∀ x y, z y = z x → a y - a x = E x (p y - p x))
    (h : ∀ x, Detect Q a z x (q (z x))) :
    Fintype.card X ≤ ∑ j, cost b (2*q j) :=
  g.menu q (fun x => (h x).isolate (w x) (E x) (diff x))

end Mettapedia.Combinatorics.WitnessRigidity.Locus
