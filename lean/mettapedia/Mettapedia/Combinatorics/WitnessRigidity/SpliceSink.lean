import Mettapedia.Combinatorics.WitnessRigidity.SpliceUniversal
import Mettapedia.Combinatorics.WitnessRigidity.SpliceCube

/-!
# Every outmap pattern occurs once on each face
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SpliceMasks
open Finset CrossRead SkipLaw
open scoped Classical

noncomputable section

variable {I : Type*} {U : Bits I → Finset I} {d : Bits I → Bits I}
variable {x y z : Bits I} {S T : Finset I} {i j : I}

theorem pattern_step (hi : i ∉ T)
    (h : ∀ S z, ∃! x, Pattern d S z T x) (S : Finset I) (z : Bits I) :
    ∃! x, Pattern d S z (insert i T) x := by
  by_cases hs : i ∈ S
  · obtain ⟨x,hx,hux⟩ := h S z
    let P := fun y => InFace S z y ∧
      ∀ j ∈ S, j ≠ i → d y j = decide (j ∈ T)
    have px : P x := ⟨hx.1,fun j hj _ => hx.2 j hj⟩
    have coincide (u v) (hu : P u) (hv : P v) (he : u i = v i) : u = v := by
      apply (h (S.erase i) v).unique
      · refine ⟨?_,fun j hj => hu.2 j (mem_erase.mp hj).2 (mem_erase.mp hj).1⟩
        intro j hj
        by_cases hn : j = i
        · exact hn.symm ▸ he
        · have hh : j ∉ S := fun hk => hj (mem_erase.mpr ⟨hn,hk⟩)
          exact (hu.1 j hh).trans (hv.1 j hh).symm
      · exact ⟨fun _ _ => rfl,fun j hj => hv.2 j (mem_erase.mp hj).2 (mem_erase.mp hj).1⟩
    obtain ⟨y,hy,_⟩ := h (S.erase i) (toggle i x)
    have py : P y := by
      refine ⟨?_,fun j hj hn => hy.2 _ (mem_erase.mpr ⟨hn,hj⟩)⟩
      intro j hj
      have hn : j ≠ i := by rintro rfl; contradiction
      exact (hy.1 j (fun hk => hj (mem_erase.mp hk).2)).trans
        ((toggle_else hn x).trans (hx.1 j hj))
    have hiy : y i ≠ x i := by rw [hy.1 i (notMem_erase i S)]; simp
    have dy : d y i = true := by
      by_contra hn
      apply hiy
      apply congrFun _ i
      apply hux
      refine ⟨py.1,?_⟩
      intro j hj
      by_cases hg : j = i
      · subst j
        simp [hi,Bool.eq_false_iff.mpr hn]
      · exact py.2 j hj hg
    refine ⟨y,⟨py.1,?_⟩,?_⟩
    · intro j hj
      by_cases hg : j = i
      · subst j; simp [dy]
      · simpa [hg] using py.2 j hj hg
    · intro u hu
      have pu : P u := ⟨hu.1,fun j hj hg => by simpa [hg] using hu.2 j hj⟩
      have hne : u i ≠ x i := by
        intro he
        have hh := hu.2 i hs
        rw [coincide u x pu px he,hx.2 i hs] at hh
        simp [hi] at hh
      apply coincide u y pu py
      exact (show ∀ a b c : Bool, a ≠ c → b ≠ c → a = b by decide) _ _ _ hne hiy
  · have hh : Pattern d S z (insert i T) = Pattern d S z T := by
      funext x
      exact propext (and_congr_right (fun _ => forall_congr' fun j =>
        forall_congr' fun hj => by simp [show j ≠ i by rintro rfl; contradiction]))
    rw [hh]
    exact h S z

theorem UniqueSinks.all_patterns (h : UniqueSinks d) (T S : Finset I) (z : Bits I) :
    ∃! x, Pattern d S z T x := by
  induction T using Finset.induction_on generalizing S z with
  | empty => exact h S z
  | @insert i T hi ih => exact pattern_step hi ih S z

variable [Fintype I]

theorem UniqueSinks.pair (h : UniqueSinks d) : CubePair d := by
  intro x y he
  by_contra hn
  push Not at hn
  let S := univ.filter (fun i => x i ≠ y i)
  let T := univ.filter (fun i => d x i = true)
  have hx : Pattern d S x T x := ⟨fun _ _ => rfl,fun j _ => by simp [T]⟩
  have hy : Pattern d S x T y := by
    refine ⟨fun j hj => ?_,fun j hj => ?_⟩
    · simpa [S,eq_comm] using hj
    · rw [← hn j (mem_filter.mp hj).2]
      simp [T]
  exact he ((h.all_patterns T S x).unique hx hy)

theorem sinks_iff : UniqueSinks (directions U) ↔ Preserves U :=
  ⟨fun h => universal_iff.mpr (pair_iff.mp h.pair),
    fun h => separated_sinks (universal_iff.mp h)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.SpliceMasks
