import Mettapedia.Combinatorics.WitnessRigidity.DisplacementComparison
import Mettapedia.Combinatorics.WitnessRigidity.ResamplingMessage
import Mathlib.Data.Finset.Max

/-!
# Any code for all future responses must pay for the hidden change
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Displacement
open Finset

open Orbit Resampling Real

theorem shortest {A B C : Type*} {R : Finset A} {P : Finset C} {l : C → ℝ}
    (cost : Code P l) (d : A → B) (report : A → C)
    (allowed : ∀ a ∈ R, report a ∈ P)
    (recovers : ∀ a ∈ R, ∀ b ∈ R, report a = report b → d a = d b) [DecidableEq B] :
    ∃ k : B → ℝ, Code (R.image d) k ∧ ∀ a ∈ R, k (d a) ≤ l (report a) := by
  classical
  by_cases h : R.Nonempty
  · have pick (b : B) : ∃ a : A, b ∈ R.image d →
        a ∈ R ∧ d a = b ∧ ∀ i ∈ R, d i = b → l (report a) ≤ l (report i) := by
      by_cases j : b ∈ R.image d
      · obtain ⟨i,u,v⟩ := mem_image.mp j
        obtain ⟨a,p,q⟩ := (R.filter fun i => d i = b).exists_min_image
          (fun i => l (report i)) ⟨i,mem_filter.mpr ⟨u,v⟩⟩
        exact ⟨a,fun _ => ⟨(mem_filter.mp p).1,(mem_filter.mp p).2,
          fun i hi e => q i (mem_filter.mpr ⟨hi,e⟩)⟩⟩
      exact ⟨h.choose,fun k => (j k).elim⟩
    choose a ha using pick
    refine ⟨fun b => l (report (a b)), cost.pull (fun b => report (a b))
      (fun b hb => allowed _ (ha b hb).1) ?_,?_⟩
    · intro u i v j e
      exact (ha u i).2.1.symm.trans ((recovers _ (ha u i).1 _ (ha v j).1 e).trans
        (ha v j).2.1)
    exact fun i hi => (ha _ (mem_image_of_mem d hi)).2.2 i hi rfl
  rw [not_nonempty_iff_eq_empty.mp h]
  exact ⟨fun _ => 0,by simp [Code]⟩

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq X] [DecidableEq Y]
  {S : Finset X} {f : X → Y} {H : X → X → Y}

omit [DecidableEq X] [DecidableEq Y] in
theorem polar_of_regular (h : Regular f H) : Polar f H := by
  refine ⟨h.add,?_⟩
  intro x y t
  rw [h.symm (x-y),h.sub,h.symm t x,h.symm t y]

theorem prediction (h : Regular f H) (s : GroupSet S) (small : Small #S #(S.image f))
    (faithful : Set.InjOn (fun w => fun t => H w t) S)
    {A : Type*} (P : X → Finset A) (l : X → A → ℝ) (cost : ∀ x, Code (P x) (l x))
    (report : X → X × X → A) (decode : X → A → X → Y)
    (works : ∀ x, ∀ p ∈ same (ker H S x) f, report x p ∈ P x ∧
      ∀ t, decode x (report x p) t = response f p.1 p.2 t) :
    467 * log #S ≤ 1000 * (sample h s).mean (fun t => l t.1 (report t.1 t.2)) := by
  have act (x : X) (p : X × X) (i : p ∈ same (ker H S x) f) :
      shift p ∈ S ∧ decode x (report x p) = H (shift p) := by
    obtain ⟨a,b⟩ := mem_filter.mp i
    obtain ⟨u,v⟩ := mem_product.mp a
    refine ⟨s.sub (mem_filter.mp u).1 (mem_filter.mp v).1,funext (fun t => ?_)⟩
    exact ((works x p i).2 t).trans (response_eq (polar_of_regular h) b t)
  have pick (x : X) := shortest (cost x) shift (report x)
    (fun p i => (works x p i).1) (fun a i b j e => faithful (act x a i).1 (act x b j).1
      ((act x a i).2.symm.trans ((congrArg (decode x) e).trans (act x b j).2)))
  choose k c good using pick
  apply (message h s small k (fun x _ => c x)).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Law.le
  intro t ht
  obtain ⟨_,i,j,e⟩ := triple.mp ht
  exact good t.1 t.2 (mem_filter.mpr ⟨mem_product.mpr ⟨i,j⟩,e⟩)

end Mettapedia.Combinatorics.WitnessRigidity.Displacement
