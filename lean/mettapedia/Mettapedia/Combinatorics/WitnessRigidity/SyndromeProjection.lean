import Mettapedia.Combinatorics.WitnessRigidity.SyndromeTrades

/-!
# A full projection supplies common completions

S is the set of inputs. Within S, every assignment on Y extends.
Once the other inputs are fixed, membership depends only on the sum
of the columns of the selected inputs. This permits simultaneous
control of all Boolean affine readings, including outputs outside S.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Syndrome

open Module

variable {ι V : Type*} [DecidableEq ι] [AddCommGroup V] [Module F V]
  {c : ι → V} {d : ι → F} {Y T U A B S x y : Finset ι} {i j : ι}
variable {M : Finset (Finset ι)} {b : F}

def Full (M : Finset (Finset ι)) (Y : Finset ι) :=
  ∀ y ⊆ Y, ∃ z ∈ M, z ∩ Y = y

def Saturated (M : Finset (Finset ι)) (S Y : Finset ι) (c : ι → V) :=
  ∀ x ∈ projection M S, ∀ y ⊆ S,
    x ∩ (S \ Y) = y ∩ (S \ Y) → total c x = total c y → y ∈ projection M S

def Outputs (M : Finset (Finset ι)) (S : Finset ι) :=
  ∀ i, ∃ (b : F) (d : ι → F), ∀ z ∈ M, bit F i z = b + total d (z ∩ S)

theorem Full.sub (h : Full M Y) (u : T ⊆ Y) : Full M T := by
  intro x hx
  obtain ⟨z,hz,g⟩ := h x (hx.trans u)
  exact ⟨z,hz,by rw [← inter_eq_left.mpr hx,← g,inter_assoc,inter_eq_right.mpr u]⟩

omit [Module F V] in
theorem Saturated.sub (h : Saturated M S Y c) (u : T ⊆ Y) : Saturated M S T c := by
  intro x hx y hy d g
  refine h x hx y hy ?_ g
  have le : S \ Y ⊆ S \ T := sdiff_subset_sdiff (Subset.refl _) u
  simpa only [inter_assoc,inter_eq_right.mpr le] using congrArg (· ∩ (S \ Y)) d

theorem merge (s : Y ⊆ S) (hx : x ⊆ Y) (hy : y ⊆ S \ Y) :
    y ∪ x ⊆ S ∧ (y ∪ x) ∩ (S \ Y) = y ∧ (y ∪ x) ∩ Y = x ∧ Disjoint y x := by
  have dj : Disjoint y Y := sdiff_disjoint.mono_left hy
  have dz : Disjoint x (S \ Y) := sdiff_disjoint.symm.mono_left hx
  exact ⟨union_subset (hy.trans sdiff_subset) (hx.trans s),
    by rw [union_inter_distrib_right,inter_eq_left.mpr hy,disjoint_iff_inter_eq_empty.mp dz,
      union_empty],
    by rw [union_inter_distrib_right,inter_eq_left.mpr hx,disjoint_iff_inter_eq_empty.mp dj,
      empty_union],dj.mono_right hx⟩

theorem split (x : Finset ι) (s : Y ⊆ S) :
    x ∩ (S \ Y) ∪ x ∩ Y = x ∩ S := by
  rw [← inter_union_distrib_left,sdiff_union_of_subset s]

omit [Module F V] in
theorem Saturated.complete (h : Saturated M S Y c) (s : Y ⊆ S) (full : Full M Y)
    (hx : x ⊆ Y) : ∃ z ⊆ S \ Y, ∀ y ⊆ Y, total c y = total c x →
      z ∪ y ∈ projection M S := by
  obtain ⟨v,hv,g⟩ := full x hx
  let z := v ∩ (S \ Y)
  have hz : z ⊆ S \ Y := inter_subset_right
  have w : z ∪ x ∈ projection M S :=
    mem_image.mpr ⟨v,hv,by rw [← g]; exact (split v s).symm⟩
  refine ⟨z,hz,?_⟩
  intro y hy eq
  obtain ⟨_,ux,_,dx⟩ := merge s hx hz
  obtain ⟨le,uy,_,dy⟩ := merge s hy hz
  exact h _ w _ le (ux.trans uy.symm) (by rw [total_union c dx,total_union c dy,eq])

omit [Module F V] in
theorem Saturated.thin (h : Saturated M S Y c) (s : Y ⊆ S) (full : Full M Y)
    (r : ∀ z ∈ M, bit F i z = b + total d (z ∩ S)) : Thin c Y d := by
  intro x hx
  obtain ⟨z,hz,w⟩ := h.complete s full hx
  refine ⟨2 - b - total d z,?_⟩
  intro y hy g eq
  obtain ⟨u,hu,e⟩ := mem_image.mp (w _ hy g)
  change u ∩ S = _ at e
  apply bit_ok i u
  rw [r u hu,e,total_union d (merge s hy hz).2.2.2,eq]
  ring

end Syndrome

end Mettapedia.Combinatorics.WitnessRigidity
