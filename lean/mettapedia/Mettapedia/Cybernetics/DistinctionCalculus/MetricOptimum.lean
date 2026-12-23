import Mettapedia.Cybernetics.DistinctionCalculus.MetricRadius

/-!
# Attainment and a matching obstruction

The optimal metric error is rational. Whenever it is positive, one
group witnesses the entire obstruction. Every possible representative
pair in that group has a walk forcing at least the optimum, while an
optimal metric supplies a pair that never forces more.
-/

namespace Mettapedia.Cybernetics.DistinctionCalculus.Tolerance
open Mettapedia.Combinatorics.WitnessRigidity.Contingent
open Finset GroupWalk
variable {V : Type*} [DecidableEq V] [Fintype V] {g : Dissimilarity V}
  {b : ℕ} {d : ℚ}

def Fits (g : Dissimilarity V) (b : ℕ) (d : ℚ) :=
  ∃ t : Tolerance V, t.Metric ∧ g.Distorts t.diameter b d

noncomputable def thresholds (g : Dissimilarity V) : Finset ℚ :=
  insert 0 ((univ : Finset (Finset V × V × V × Fin (Fintype.card V))).image fun p =>
    deficit g p.1 p.2.1 p.2.2.1 p.2.2.2.val)

theorem deficit_mem (g : Dissimilarity V) (s : Finset V) (x y : V) {k : ℕ}
    (bound : k+2 ≤ Fintype.card V) : deficit g s x y k ∈ thresholds g := by
  apply mem_insert_of_mem
  exact mem_image.mpr ⟨(s,x,y,⟨k,by omega⟩),mem_univ _,rfl⟩

/-- Rounding downward to the preceding nonnegative threshold preserves
feasibility. No continuity hypothesis is necessary. -/
theorem round_down (hb : 2 ≤ b) (hd : 0 ≤ d) (ok : Fits g b d) :
    ∃ e ∈ thresholds g, 0 ≤ e ∧ e ≤ d ∧ Fits g b e := by
  let F := (thresholds g).filter (· ≤ d)
  have zero : 0 ∈ F := mem_filter.mpr ⟨mem_insert_self ..,hd⟩
  let e := F.max' ⟨0,zero⟩
  obtain ⟨mem,le⟩ := mem_filter.mp (F.max'_mem ⟨0,zero⟩)
  have he : 0 ≤ e := le_max' _ _ zero
  refine ⟨e,mem,he,le,(radius_iff hb he).mpr ?_⟩
  intro s size big
  obtain ⟨x,hx,y,hy,ne,test⟩ := (radius_iff hb hd).mp ok s size big
  exact ⟨x,hx,y,hy,ne,fun k h =>
    le_max' F _ (mem_filter.mpr ⟨deficit_mem _ _ _ _ h,test k h⟩)⟩

theorem optimum (g : Dissimilarity V) (hb : 2 ≤ b) :
    ∃ d ∈ thresholds g, IsLeast {e | 0 ≤ e ∧ Fits g b e} d := by
  classical
  have huge : Fits g b 1 := by
    let a : Tolerance V := ofReport (fun _ => ())
    refine ⟨a,ofReport_metric _,?_,?_⟩
    · intro s _
      exact (a.diameter.bounded _).trans (le_add_of_nonneg_left (g.nonneg _))
    · intro s _
      exact (g.bounded _).trans (le_add_of_nonneg_left (a.diameter.nonneg _))
  let F := (thresholds g).filter (fun e => 0 ≤ e ∧ Fits g b e)
  obtain ⟨e,he,lo,_,yes⟩ := round_down hb zero_le_one huge
  have ne : F.Nonempty := ⟨e,mem_filter.mpr ⟨he,lo,yes⟩⟩
  obtain ⟨h1,h2⟩ := mem_filter.mp (F.min'_mem ne)
  refine ⟨F.min' ne,h1,h2,?_⟩
  rintro d ⟨hd,h⟩
  obtain ⟨z,hz,pos,le,ok⟩ := round_down hb hd h
  exact (min'_le F z (mem_filter.mpr ⟨hz,pos,ok⟩)).trans le

theorem critical_group (hb : 2 ≤ b) (pos : 0 < d)
    (best : IsLeast {e | 0 ≤ e ∧ Fits g b e} d) :
    ∃ s : Finset V, s.card ≤ b ∧ 1 < s.card ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
        ∃ k, k+2 ≤ Fintype.card V ∧ d ≤ deficit g s x y k := by
  let F := (thresholds g).filter (· < d)
  have zero : 0 ∈ F := mem_filter.mpr ⟨mem_insert_self ..,pos⟩
  let e := F.max' ⟨0,zero⟩
  have he : 0 ≤ e := le_max' _ _ zero
  have lt : e < d := (mem_filter.mp (F.max'_mem ⟨0,zero⟩)).2
  by_contra! no
  apply lt.not_ge
  refine best.2 ⟨he,(radius_iff hb he).mpr ?_⟩
  intro s size big
  obtain ⟨x,hx,y,hy,ne,test⟩ := no s size big
  exact ⟨x,hx,y,hy,ne,fun k h =>
    le_max' F _ (mem_filter.mpr ⟨deficit_mem _ _ _ _ h,test k h⟩)⟩

end Mettapedia.Cybernetics.DistinctionCalculus.Tolerance
