import Mettapedia.Combinatorics.WitnessRigidity.ChoicePeriod
import Mathlib.Data.Set.Card

/-!
# An exact optimization principle for linear observers

Vertices are occurrences of the inputs we charge for. A rooted forest
asks to identify every vertex with its parent. All requests must be
jointly safe. Linear dependence of their feature differences is allowed.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Choice
open Submodule
variable {F V X Y Z : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Every non-root points to a strictly lower vertex. -/
structure Forest (X : Type*) where
  parent : X → X
  height : X → ℕ
  falls : ∀ x, parent x ≠ x → height (parent x) < height x

namespace Forest

def roots (T : Forest X) := {x | T.parent x = x}

noncomputable def edges (T : Forest X) := T.rootsᶜ.ncard

def requests (T : Forest X) (F : Type*) [Field F] [Module F V] (φ : X → V) :=
  span F (Set.range fun x => φ x - φ (T.parent x))

theorem request_le (T : Forest X) {φ : X → V} {K : Submodule F V} :
    T.requests F φ ≤ K ↔ ∀ x, φ x - φ (T.parent x) ∈ K := by
  rw [requests,span_le]
  exact ⟨fun h x => h ⟨x,rfl⟩,by rintro h _ ⟨x,rfl⟩; exact h x⟩

theorem reach (T : Forest X) {f : X → Y} (ok : ∀ x, f x = f (T.parent x)) (x : X) :
    ∃ r ∈ T.roots, f r = f x := by
  by_cases hx : T.parent x = x
  · exact ⟨x,hx,rfl⟩
  obtain ⟨r,h,e⟩ := T.reach ok (T.parent x)
  exact ⟨r,h,e.trans (ok x).symm⟩
termination_by T.height x
decreasing_by exact T.falls _ hx

/-- A star in each fibre, even on an empty vertex type. -/
theorem stars (f : X → Y) :
    ∃ T : Forest X, (∀ x, f x = f (T.parent x)) ∧ Set.InjOn f T.roots := by
  classical
  let p (x : X) := (show ∃ r, f r = f x from ⟨x,rfl⟩).choose
  have hp (x : X) : f (p x) = f x := (show ∃ r, f r = f x from ⟨x,rfl⟩).choose_spec
  have same (x y : X) (e : f x = f y) : p x = p y := by
    unfold p
    congr 1
    exact funext fun r => by rw [e]
  have idem (x : X) : p (p x) = p x := same _ _ (hp x)
  refine ⟨⟨p,fun x => if p x = x then 0 else 1,?_⟩,fun x => (hp x).symm,?_⟩
  · intro x h
    simp [idem,h]
  · intro x hx y hy e
    exact (show p x = x from hx).symm.trans ((same x y e).trans hy)

variable [Finite X]

omit [Finite X] in
theorem root_count (T : Forest X) {f : X → Y} (ok : ∀ x, f x = f (T.parent x)) :
    Set.range f = f '' T.roots := by
  ext y
  exact ⟨by rintro ⟨x,rfl⟩; exact T.reach ok x, fun ⟨r,_,e⟩ => ⟨r,e⟩⟩

theorem bound (T : Forest X) {f : X → Y} (ok : ∀ x, f x = f (T.parent x)) :
    T.edges + (Set.range f).ncard ≤ Nat.card X := by
  rw [T.root_count ok]
  exact (Nat.add_le_add_left Set.ncard_image_le _).trans_eq (Set.ncard_compl_add_ncard T.roots)

theorem realize (f : X → Y) :
    ∃ T : Forest X, (∀ x, f x = f (T.parent x)) ∧
      T.edges + (Set.range f).ncard = Nat.card X := by
  obtain ⟨T,ok,inj⟩ := stars f
  refine ⟨T,ok,?_⟩
  rw [T.root_count ok,(Set.ncard_image_iff (Set.toFinite _)).mpr inj]
  exact Set.ncard_compl_add_ncard T.roots

end Forest

variable {K L : Submodule F V} {φ : X → V} {D : Set V}

/-- The output seen when exactly K is erased. -/
def view (K : Submodule F V) (φ : X → V) (x : X) := K.mkQ (φ x)

theorem view_eq {x y : X} :
    view K φ x = view K φ y ↔ φ x - φ y ∈ K :=
  Submodule.Quotient.eq K

variable [Finite X]

/-- A lower bound for all linear compressions is equivalent to an
upper bound on the number of jointly admissible forest edges. -/
theorem forest_iff (F : Type*) [Field F] [Module F V] (D : Set V) (φ : X → V) (n : ℕ) :
    (∀ K : Submodule F V, Safe D K → n ≤ (Set.range (view K φ)).ncard) ↔
    ∀ T : Forest X, Safe D (T.requests F φ) → T.edges + n ≤ Nat.card X := by
  constructor
  · intro h T s
    have e : ∀ x, view (T.requests F φ) φ x = view (T.requests F φ) φ (T.parent x) :=
      fun x => view_eq.mpr (T.request_le.mp le_rfl x)
    exact (Nat.add_le_add_left (h _ s) _).trans (T.bound e)
  · intro h K s
    obtain ⟨T,e,card⟩ := Forest.realize (view K φ)
    have le : T.requests F φ ≤ K := T.request_le.mpr (fun x => view_eq.mp (e x))
    exact Nat.le_of_add_le_add_left ((h T (down D le s)).trans_eq card.symm)

theorem range_mono {f : X → Y} {g : X → Z}
    (h : ∀ x y, f x = f y → g x = g y) :
    (Set.range g).ncard ≤ (Set.range f).ncard := by
  obtain ⟨T,e,card⟩ := Forest.realize f
  exact Nat.le_of_add_le_add_left
    ((T.bound (f := g) (fun x => h _ _ (e x))).trans_eq card.symm)

theorem view_anti (φ : X → V) (h : K ≤ L) :
    (Set.range (view L φ)).ncard ≤ (Set.range (view K φ)).ncard :=
  range_mono fun _ _ e => view_eq.mpr (h (view_eq.mp e))

theorem maximal_iff (F : Type*) [Field F] [Module F V]
    (D : Set V) (φ : X → V) (n : ℕ) :
    (∀ K : Submodule F V, Safe D K → n ≤ (Set.range (view K φ)).ncard) ↔
    ∀ K : Submodule F V, Maximal (Safe D) K → n ≤ (Set.range (view K φ)).ncard := by
  refine ⟨fun h K m => h K m.1,fun h K s => ?_⟩
  obtain ⟨M,m,le⟩ := extend s
  exact (h M m).trans (view_anti _ le)

end Mettapedia.Combinatorics.WitnessRigidity.Choice
