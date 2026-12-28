import MettapediaFourColor.LocalPortOddRimBlocked

/-!
# No fixed two-round schedule synchronizes all the starts
-/
namespace FourColor.Augment.Local.Port.Dual.OddRim
open SimpleGraph Mettapedia.GraphTheory.FourColor
open Moment.Chamber Moment.Chamber.Layer Moment.Chamber.Layer.Batch
open FiniteBipyramid
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {k : ℕ}

open Crown (ink)

def Unite (S : Set (Index k)) :=
  ∃ q, Vertex.Proper (FiniteBipyramid.graph (2*k)) q ∧
    ∀ i ∈ S, ToTarget (polesOff k) (blocked i) q (ink 2) (ink 1)

theorem no_common {q : Site k → Ink} {e : Ink}
    (v : e ≠ 0) (ne : ink 2 ≠ e)
    (all : ∀ i, ToTarget (polesOff k) (blocked i) q (ink 2) e) : False := by
  let f (i : Index k) := Batch.cut e q (rim i)
  have change (i : Index k) : f i ≠ f (i+1) := by
    obtain ⟨_,r,t⟩ := all i
    have h := (target_iff (proper i) t.last r.nz v ne).mp (all i)
    apply h (next i)
    simp only [Batch.cut,Layer.bit_eq]
    exact (one_seam i i).mpr rfl
  have count := Layer.even_ring f change
  obtain ⟨n,h⟩ := count
  omega

theorem proper_subset (S : Set (Index k)) : Unite S ↔ S ≠ Set.univ := by
  constructor
  · rintro ⟨q,_,h⟩ rfl
    exact no_common (e := ink 1) (by decide +kernel) (by decide +kernel)
      (fun i => h i (Set.mem_univ _))
  intro miss
  obtain ⟨j,hj⟩ : ∃ j, j ∉ S := by
    by_contra! h
    exact miss (Set.eq_univ_of_forall h)
  refine ⟨finish j,final_full j,fun i hi => ?_⟩
  exact (fixed_pair i j (proper i) (fun _ => rfl)).mpr (fun eq => hj (eq ▸ hi))

theorem distinct {i j : Index k} (h : blocked i = blocked j) : i = j := by
  apply (one_seam j i).mp
  have atX (x) : seam i x = seam j x := congrArg Prod.snd (congrFun h (rim x))
  rw [← atX,← atX]
  exact (one_seam i i).mpr rfl

end
end FourColor.Augment.Local.Port.Dual.OddRim
