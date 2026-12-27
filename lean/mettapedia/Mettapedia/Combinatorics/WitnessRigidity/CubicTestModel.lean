import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Ring

/-!
# Products of local tests

A target is normalized to evaluate to one. Each local factor lies in a
plane through the target. Its tag names that plane and its height is an
affine coordinate on the available directions in the plane. A cubic
missing the target gives at most three such directions per plane.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CubicTest
open Finset
open scoped Classical

structure Probe (I : Type*) where
  Tag : Type*
  tag : I → Tag
  height : I → ℚ
  test : (I → ℚ) → Prop
  shift : ∀ t, test (fun i => height i - t)
  flat : ∀ f, test f → ∀ i j, tag i = tag j → f i - f j = height i - height j
  separate : ∀ i j, tag i ≠ tag j → ∃ f, test f ∧ f i = 0 ∧ f j = 0
  cap : ∀ s : Finset I, (∀ i ∈ s, ∀ j ∈ s, tag i = tag j) → (s.image height).card ≤ 3

variable {I : Type*} {a b c d : Probe I} {s t u : Finset I}
variable {w f g : I → ℚ} {L : List (Probe I)} {i j k : I}

def Flat (a : Probe I) (s : Finset I) := ∀ i ∈ s, ∀ j ∈ s, a.tag i = a.tag j

def Kill (a : Probe I) (t : Finset I) :=
  ∃ f, a.test f ∧ ∀ i ∈ t, f i = 0

def Form : List (Probe I) → (I → ℚ) → Prop
  | [], f => f = 1
  | a :: L, h => ∃ f g, a.test f ∧ Form L g ∧ h = f*g

def Exact (s : Finset I) (w : I → ℚ) (L : List (Probe I)) :=
  ∀ f, Form L f → ∑ i ∈ s, w i * f i = 1

def Costs (s : Finset I) (L : List (Probe I)) := ∃ w, Exact s w L

theorem Form.some (L : List (Probe I)) : ∃ f, Form L f := by
  induction L with
  | nil => exact ⟨1,rfl⟩
  | cons a L ih =>
    obtain ⟨f,h⟩ := ih
    exact ⟨_,_,_,a.shift 0,h,rfl⟩

theorem Exact.nonempty (e : Exact s w L) : s.Nonempty := by
  obtain ⟨f,h⟩ := Form.some L
  by_contra! empty
  have eq := e _ h
  simp [empty] at eq

theorem Exact.contract (e : Exact s w (a::L)) (hf : a.test f) :
    Exact s (w*f) L := by
  intro g hg
  have h := e (f*g) ⟨f,g,hf,hg,rfl⟩
  simpa only [Pi.mul_apply,mul_assoc] using h

theorem Exact.tail (e : Exact s w (a::L)) (hf : a.test f)
    (zero : ∀ i ∈ t, f i = 0) : Exact (s \ t) (w*f) L := by
  intro g hg
  rw [← e.contract hf g hg]
  apply sum_subset sdiff_subset
  intro i hi out
  have m : i ∈ t := by_contra fun n => out (mem_sdiff.mpr ⟨hi,n⟩)
  simp [zero i m]

theorem Costs.drop (p : Costs s (a::L)) (kill : Kill a t) : Costs (s \ t) L := by
  obtain ⟨w,e⟩ := p
  obtain ⟨f,h,z⟩ := kill
  exact ⟨_,e.tail h z⟩

theorem Costs.bound (p : Costs s (a::L)) (sub : t ⊆ s) (kill : Kill a t)
    {n : ℕ} (min : ∀ v, Costs v L → n ≤ v.card) : n + t.card ≤ s.card := by
  have lower := min _ (p.drop kill)
  have size := card_le_card sub
  rw [card_sdiff_of_subset sub] at lower
  omega

end Mettapedia.Combinatorics.WitnessRigidity.CubicTest
