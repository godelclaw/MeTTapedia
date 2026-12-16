import Mettapedia.Combinatorics.WitnessRigidity.Rectangles

/-!
# Gluing witnesses of additive constraints

The partial views T and S of a witness can overlap. They glue when
their common bits agree and their contributions add to the target.
For two already valid witnesses, the latter condition just compares
their sums on T. Cancellation is sufficient.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι J G : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq J]
  [AddCancelCommMonoid G] [DecidableEq G] {c : J → G} {a : G}
  {D : CopyMap ι J} {M S T z w b : Finset J} {U V : Finset ι}

def overlapKey (T S : Finset J) (c : J → G) (z : Finset J) :=
  (z ∩ (T ∩ S),∑ j ∈ z ∩ T, c j)

omit [DecidableEq J] in
private theorem mem_fibre' : z ∈ fibre M c a ↔ z ⊆ M ∧ (∑ j ∈ z, c j) = a := by
  rw [fibre,mem_filter,mem_powerset]

omit [Fintype ι] in
theorem agree_restrict (e : z ∩ S = w ∩ S) (hj : T ⊆ S) :
    z ∩ T = w ∩ T := by
  simpa only [inter_assoc,inter_eq_right.mpr hj] using congrArg (fun x => x ∩ T) e

theorem sum_from_right (h : M ⊆ T ∪ S) (hb : b ∈ fibre M c a)
    (hw : w ∈ fibre M c a) (he : b ∩ S = w ∩ S) :
    (∑ j ∈ b ∩ T, c j) = ∑ j ∈ w ∩ T, c j := by
  obtain ⟨hb,eb⟩ := mem_fibre'.mp hb
  obtain ⟨hw,ew⟩ := mem_fibre'.mp hw
  have eq : b \ T = w \ T := by
    ext j
    rw [mem_sdiff,mem_sdiff]
    by_cases hj : j ∈ T
    · simp [hj]
    have hj' (hz : j ∈ M) : j ∈ S := (mem_union.mp (h hz)).resolve_left hj
    exact ⟨fun ⟨hi,_⟩ => ⟨(mem_inter.mp (he ▸ mem_inter.mpr ⟨hi,hj' (hb hi)⟩ : j ∈ w ∩ S)).1,hj⟩,
      fun ⟨hi,_⟩ => ⟨(mem_inter.mp (he.symm ▸ mem_inter.mpr ⟨hi,hj' (hw hi)⟩ : j ∈ b ∩ S)).1,hj⟩⟩
  apply add_left_cancel (a := ∑ j ∈ b \ T, c j)
  calc
    _ = a := by rw [← sum_union (disjoint_sdiff_inter b T),sdiff_union_inter,eb]
    _ = _ := by rw [eq,← sum_union (disjoint_sdiff_inter w T),sdiff_union_inter,ew]

theorem gluing (h : M ⊆ T ∪ S) (hz : z ∈ fibre M c a) (hw : w ∈ fibre M c a) :
    (∃ b ∈ fibre M c a, b ∩ T = z ∩ T ∧ b ∩ S = w ∩ S) ↔
      overlapKey T S c z = overlapKey T S c w := by
  simp only [overlapKey,Prod.mk.injEq]
  constructor
  · rintro ⟨b,hb,et,es⟩
    exact ⟨(agree_restrict et inter_subset_left).symm.trans (agree_restrict es inter_subset_right),
      by rw [← et]; exact sum_from_right h hb hw es⟩
  rintro ⟨he,hc⟩
  obtain ⟨hz,_⟩ := mem_fibre'.mp hz
  obtain ⟨hw,ew⟩ := mem_fibre'.mp hw
  refine ⟨w \ T ∪ z ∩ T,mem_fibre'.mpr ⟨union_subset (sdiff_subset.trans hw)
    (inter_subset_left.trans hz),?_⟩,?_,?_⟩
  · rw [sum_union (by exact disjoint_sdiff_self_left.mono_right inter_subset_right),hc,
      ← sum_union (disjoint_sdiff_inter w T),sdiff_union_inter,ew]
  · simp [union_inter_distrib_right,inter_assoc]
  · rw [union_inter_distrib_right,inter_assoc z T S,he,← inter_assoc w T S,
      ← union_inter_distrib_right,sdiff_union_inter]

theorem CopyMap.splice_iff (D : CopyMap ι J) (hd : Disjoint U V) (hu : U ∪ V = univ) :
    D.out b = splice U V (D.out z) (D.out w) ↔
      b ∩ U.image D.label = z ∩ U.image D.label ∧ b ∩ V.image D.label = w ∩ V.image D.label := by
  rw [← D.agree,← D.agree]
  constructor
  · intro e
    rw [e]
    exact splice_cut hd inter_subset_right inter_subset_right
  · rintro ⟨hl,hr⟩
    rw [splice,← hl,← hr,← inter_union_distrib_left,hu,inter_univ]

/-- Every active label has at least one physical occurrence. -/
def CopyMap.Covers (D : CopyMap ι J) (M : Finset J) : Prop :=
  ∀ j ∈ M, ∃ i, D.label i = j

theorem CopyMap.Covers.subset (hh : D.Covers M) (hu : U ∪ V = univ) :
    M ⊆ U.image D.label ∪ V.image D.label := by
  rw [← image_union,hu]
  intro j hj
  obtain ⟨i,hi⟩ := hh _ hj
  exact mem_image.mpr ⟨i,mem_univ _,hi⟩

/-- At every physical cut the complete statistic is the assignment
on the shared labels and one partial sum. -/
theorem CopyMap.Covers.blocks (hh : D.Covers M) (hd : Disjoint U V) (hu : U ∪ V = univ)
    (c : J → G) (a : G) : BlockKey (fibre M c a) D.out U V
      (overlapKey (U.image D.label) (V.image D.label) c) := by
  refine ⟨hd,?_⟩
  intro z hz w hw
  rw [mem_image,← gluing (hh.subset hu) hz hw]
  simp only [D.splice_iff hd hu]

end Mettapedia.Combinatorics.WitnessRigidity
