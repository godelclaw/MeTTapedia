import Mettapedia.Combinatorics.WitnessRigidity.QuadraticInference
import Mettapedia.Combinatorics.WitnessRigidity.Interpolation

/-!
# Recovering small projections from a local set of zero faces

Read moments at sets meeting the complement of Y in at most k
coordinates. A weight budget promotes truncated agreement to full
agreement on these projections. The signed tables and the field
are arbitrary.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace LocalMoments

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
  {f g h u v : Finset ι → K} {Y y x z S T : Finset ι} {i : ι} {k m n : ℕ}

def Window (Y : Finset ι) (k n : ℕ) (f g : Finset ι → K) :=
  ∀ T : Finset ι, (T \ Y).card ≤ k → T.card < n → face f T ∅ = face g T ∅

theorem Window.symm (e : Window Y k n f g) : Window Y k n g f :=
  fun T a b => (e T a b).symm

theorem Window.diff (e : Window Y k n f g) (sub : (S \ Y).card ≤ k) :
    Vanishes (face (f-g) S) n := by
  intro T ht
  rw [face_project]
  have cut : (S ∩ T) \ Y ⊆ S \ Y := sdiff_subset_sdiff inter_subset_left (Subset.refl _)
  have eq := e _ ((card_le_card cut).trans sub) (lt_of_le_of_lt (card_le_card inter_subset_right) ht)
  simpa only [face,Pi.sub_apply,sum_sub_distrib] using sub_eq_zero.mpr eq

variable [DecidableEq K]

theorem projected_le (f : Finset ι → K) (S : Finset ι) :
    weight (face f S) ≤ weight f := by
  have sub : hits (face f S) ⊆ projection (hits f) S := by
    intro z hz
    by_contra no
    apply mem_hits.mp hz
    exact transfer_zero (fun x hx e => no (mem_image.mpr ⟨x,mem_hits.mpr hx,e⟩))
  exact (card_le_card sub).trans card_image_le

theorem diff_le (f g : Finset ι → K) : weight (f-g) ≤ weight f + weight g := by
  have sub : hits (f-g) ⊆ hits f ∪ hits g := by
    intro x hx
    by_contra no
    simp [mem_hits] at no
    exact mem_hits.mp hx (by simp [no.1,no.2])
  exact (card_le_card sub).trans (card_union_le ..)

theorem Window.project (e : Window Y k n f g) (sub : (S \ Y).card ≤ k)
    (low : weight (f-g) < 2^n) : face f S = face g S := by
  funext x
  by_contra h
  have nz : face (f-g) S x ≠ 0 := by
    simpa only [face,Pi.sub_apply,sum_sub_distrib] using sub_ne_zero.mpr h
  have b := (e.diff sub).minimum (weight_pos.mpr ⟨x,nz⟩)
  exact (b.trans (projected_le _ _)).not_gt low

theorem Window.both (e : Window Y k n f g) (sub : (S \ Y).card ≤ k)
    (low : weight f + weight g < 2^n) : face f S = face g S :=
  e.project sub (lt_of_le_of_lt (diff_le f g) low)

end LocalMoments

end Mettapedia.Combinatorics.WitnessRigidity
