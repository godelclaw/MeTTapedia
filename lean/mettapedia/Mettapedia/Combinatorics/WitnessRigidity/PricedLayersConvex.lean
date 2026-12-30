import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Convex.Combination
import Mettapedia.Combinatorics.WitnessRigidity.PricedLayersSchedule

/-!
# The convex hull of locally bounded loads at fixed prices
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Priced.Layers
open Finset
open scoped Classical

noncomputable section

variable {W X P : Type*} [Preorder P]
variable {R : W → X → Prop} {p : W → X → P} {S T : Finset W}

def pure (R : W → X → Prop) (p : W → X → P) (S : Finset W) : Set (W → ℝ) :=
  {u | ∃ T ⊆ S, Private R p T ∧ u = piece T 1}

def fractional (R : W → X → Prop) (p : W → X → P) (S : Finset W) : Set (W → ℝ) :=
  {u | ∃ T ⊆ S, Positive u T ∧ Light R p T u 1 ∧ ∀ z, u z = piece T (u z) z}

theorem point : pure R p S ⊆ fractional R p S := by
  rintro _ ⟨T,ht,hp,rfl⟩
  refine ⟨T,ht,fun y hy => by simp [piece,hy],?_,fun z => by simp [piece]⟩
  intro y hy
  obtain ⟨x,hx,he⟩ := hp y hy
  have hh : test R p T x (p y x) = {y} := by
    ext z
    rw [mem_test,mem_singleton]
    exact ⟨fun h => he z h.1 h.2.1 h.2.2,by rintro rfl; exact ⟨hy,hx,le_rfl⟩⟩
  exact ⟨x,hx,by simp [hh,piece,hy]⟩

theorem batch_sum {A : Type*} (D : List A) (f : A → ℝ) :
    ∑ i, f (D.get i) = (D.map f).sum := by
  rw [← List.sum_ofFn,← Function.comp_def,← List.map_ofFn,List.ofFn_get]

theorem convex {D : List (Batch W ℝ)}
    (hd : ∀ d ∈ D, 0 ≤ d.2 ∧ piece d.1 (1:ℝ) ∈ pure R p S)
    (ht : time D = 1) :
    contribution D ∈ convexHull ℝ (pure R p S) := by
  let w (i : Fin D.length) := (D.get i).2
  let z (i : Fin D.length) := piece (D.get i).1 (1:ℝ)
  have he : contribution D = ∑ i, w i • z i := by
    funext y
    rw [Finset.sum_apply]
    unfold contribution
    rw [← batch_sum]
    apply sum_congr rfl
    intro i _
    simp [w,z,piece]
  rw [he]
  apply (convex_convexHull _ _).sum_mem
  · exact fun i _ => (hd _ (List.get_mem _ _)).1
  · exact (batch_sum D Prod.snd).trans ht
  · exact fun i _ => subset_convexHull _ _ (hd _ (List.get_mem _ _)).2

theorem hull (R : W → X → Prop) (p : W → X → P) (S : Finset W) :
    convexHull ℝ (fractional R p S) = convexHull ℝ (pure R p S) := by
  refine Set.Subset.antisymm (convexHull_min ?_ (convex_convexHull _ _)) (convexHull_mono point)
  rintro u ⟨T,ht,hu,hl,hf⟩
  obtain ⟨D,⟨hs,_⟩,_,hb,he⟩ := schedule hu hl zero_le_one
  let D' : List (Batch W ℝ) := (∅,1-time D)::D
  have hh : u = contribution D' := by
    funext z
    change u z = piece ∅ _ z + contribution D z
    rw [he,← hf z]
    simp [piece]
  rw [hh]
  apply convex
  · intro d hd
    rcases List.mem_cons.mp hd with rfl|hd'
    · exact ⟨sub_nonneg.mpr hb,∅,empty_subset _,by simp [Private],rfl⟩
    exact ⟨(hs d hd').2.1.le,_,(hs d hd').1.trans ht,(hs d hd').2.2,rfl⟩
  · exact sub_add_cancel _ _

end

end Mettapedia.Combinatorics.WitnessRigidity.Priced.Layers
