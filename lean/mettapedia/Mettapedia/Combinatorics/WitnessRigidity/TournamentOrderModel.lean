import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Order

/-!
# Ordering a finite tournament so that every module is an interval

A module is a set whose members look alike to every outside vertex.
The induction also respects each cut with all arcs pointing across it.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TournamentOrder
open Finset
open scoped Classical

variable {A : Type*} {T : A → A → Prop} {s : Finset A} {B : A → Prop}
variable {f g : A → ℕ} {a b c p : A}

noncomputable section

structure Tournament (T : A → A → Prop) : Prop where
  irr : ∀ a, ¬ T a a
  swap : ∀ a b, a ≠ b → (T a b ↔ ¬ T b a)

/-- Vertices outside the set see all its members in the same direction. -/
def Uniform (T : A → A → Prop) (s : Finset A) (B : A → Prop) :=
  ∀ x ∈ s, ¬ B x → ∀ y ∈ s, B y → ∀ z ∈ s, B z → (T x y ↔ T x z)

def Across (U : A → A → Prop) (s : Finset A) (B : A → Prop) :=
  ∀ x ∈ s, B x → ∀ y ∈ s, ¬ B y → U x y

def Interval (f : A → ℕ) (s : Finset A) (B : A → Prop) :=
  ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, f x < f y → f y < f z → B x → B z → B y

structure Layout (T : A → A → Prop) (s : Finset A) (f : A → ℕ) : Prop where
  sep : ∀ x ∈ s, ∀ y ∈ s, f x = f y → x = y
  cut : ∀ B, Across T s B → Across (fun x y => f x < f y) s B
  convex : ∀ B, Uniform T s B → Interval f s B

theorem Tournament.asymm (h : Tournament T) (hab : T a b) : ¬ T b a :=
  (h.swap _ _ (by rintro rfl; exact h.irr _ hab)).mp hab

theorem Uniform.shrink {u : Finset A} (h : Uniform T s B) (hu : u ⊆ s) : Uniform T u B :=
  fun x hx hn y hy hp z hz hq => h x (hu hx) hn y (hu hy) hp z (hu hz) hq

theorem Across.shrink {u : Finset A} (h : Across T s B) (hu : u ⊆ s) : Across T u B :=
  fun x hx hp y hy hn => h x (hu hx) hp y (hu hy) hn

theorem Layout.replace (h : Layout T s f)
    (he : ∀ x ∈ s, ∀ y ∈ s, f x < f y ↔ g x < g y) : Layout T s g := by
  constructor
  · intro x hx y hy hxy
    apply h.sep _ hx _ hy
    exact le_antisymm (le_of_not_gt fun hg => hxy.not_gt ((he y hy x hx).mp hg))
      (le_of_not_gt fun hg => hxy.not_lt ((he x hx y hy).mp hg))
  · intro D hd x hx hp y hy hn
    exact (he x hx y hy).mp (h.cut D hd x hx hp y hy hn)
  · intro D hd x hx y hy z hz hxy hyz
    exact h.convex D hd x hx y hy z hz ((he x hx y hy).mpr hxy)
      ((he y hy z hz).mpr hyz)

def left (s : Finset A) (T : A → A → Prop) (p : A) :=
  s.filter (fun x => T x p)

def right (s : Finset A) (T : A → A → Prop) (p : A) :=
  s.filter (fun x => T p x)

theorem mem_left : a ∈ left s T p ↔ a ∈ s ∧ T a p := mem_filter
theorem mem_right : a ∈ right s T p ↔ a ∈ s ∧ T p a := mem_filter

structure Split (s : Finset A) (T : A → A → Prop) (p : A) (f : A → ℕ) : Prop where
  pivot : p ∈ s
  lower : ∀ x ∈ s, f x < f p ↔ T x p
  upper : ∀ x ∈ s, f p < f x ↔ T p x
  lo : Layout T (left s T p) f
  hi : Layout T (right s T p) f

end

end Mettapedia.Combinatorics.WitnessRigidity.TournamentOrder
