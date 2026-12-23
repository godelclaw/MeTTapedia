import Mettapedia.Combinatorics.WitnessRigidity.MaskSignalDifference

/-!
# Distinguishing an observed answer by adaptively querying the input

A uniformly random hidden input is used under either task. The
observer receives the answer for free, then chooses a tree according
to the answer. All integer scores include indicators of arbitrary events.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.MaskSignal
open Finset ParityFace LocalCertificate.Cylinder
open scoped Classical
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {v : (I → Bool) → ℤ} {l : ℤ} {s : Finset I} {x : I → Bool}
variable {p f g : (I → Bool) → Bool} {d : ℕ}
variable {A : Type*} {k : ℕ}

def score (R : (I → Bool) → A) (t : A → QueryTree I Bool ℤ k) := ∑ x, (t (R x)).run x

def Same (k : ℕ) (R S : (I → Bool) → A) :=
  ∀ t : A → QueryTree I Bool ℤ k, score R t = score S t

theorem Same.map {B : Type*} {R S : (I → Bool) → A} (h : Same k R S) (a : A → B) :
    Same k (a ∘ R) (a ∘ S) := fun t => h (t ∘ a)

theorem cylinder_test (s : Finset I) (x : I → Bool) (a : A → ℤ) :
    ∃ t : A → QueryTree I Bool ℤ s.card, ∀ R : (I → Bool) → A,
      score R t = mass (a ∘ R) s x := by
  let next := fun b : A => fun y : I → Bool =>
    QueryTree.done (Q := I) (V := Bool) (k := 0)
      (if ∀ i ∈ s, x i = y i then a b else 0)
  have he : 0 + s.toList.length = s.card := by simp
  rw [← he]
  refine ⟨fun b => LocalCertificate.batch (fun _ => false) (next b) s.toList,fun R => ?_⟩
  rw [score,mass,cylinder,sum_filter]
  refine sum_congr rfl fun z _ => ?_
  obtain ⟨y,hy,_,hr,_⟩ := LocalCertificate.batch_set (fun _ => false) (next (R z)) s z
  have hh : (∀ i ∈ s, x i = y i) ↔ ∀ i ∈ s, x i = z i :=
    ⟨fun h i hi => (h i hi).trans (hy i hi),fun h i hi => (h i hi).trans (hy i hi).symm⟩
  simp [hr,next,QueryTree.run,hh]

theorem detect {R S : (I → Bool) → A} (a : A → ℤ)
    (hx : R x ≠ S x) (hi : Function.Injective a)
    (hv : Eigen l (fun y => a (R y) - a (S y))) :
    ∃ s : Finset I, l + 2 * s.card = Fintype.card I ∧ ¬ Same s.card R S := by
  obtain ⟨s,hs,hh⟩ := visible hv (x := x) (sub_ne_zero.mpr (fun e => hx (hi e)))
  obtain ⟨t,ht⟩ := cylinder_test s x a
  refine ⟨s,hs,fun h => hh ?_⟩
  have he := h t
  rw [ht,ht] at he
  rw [mass,sum_sub_distrib]
  exact sub_eq_zero.mpr he

theorem same_bool (hv : Eigen l (diff f g)) (hk : l + 2 * k < Fintype.card I) :
    Same k f g := by
  intro t
  have hh (x : I → Bool) : (t (f x)).run x - (t (g x)).run x =
      diff f g x * (t true).run x - diff f g x * (t false).run x := by
    unfold diff
    cases f x <;> cases g x <;> simp [bit]
    ring
  rw [score,score,← sub_eq_zero,← sum_sub_distrib,sum_congr rfl (fun x _ => hh x),
    sum_sub_distrib]
  simpa only [id_eq] using sub_eq_zero.mpr ((depth hv (t true) hk id).trans
    (depth hv (t false) hk id).symm)

end Mettapedia.Combinatorics.WitnessRigidity.MaskSignal
