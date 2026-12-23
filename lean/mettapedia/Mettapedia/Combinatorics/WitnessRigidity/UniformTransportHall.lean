import Mathlib.Combinatorics.Hall.Finite
import Mettapedia.Combinatorics.WitnessRigidity.UniformTransportWitness

/-!
# A perfect matching inside the support of a fractional one

Hall's inequality follows by counting the total incident mass in two
ways. The source and target need not have the same type.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.UniformTransport
open Finset JointTest TreeTransport
open scoped Classical


variable {X Y : Type*} [Fintype X] [Fintype Y]
variable {s : Finset X} {t : Finset Y} {π : X × Y → ℝ}

theorem representatives (hj : Joint (mark s) (mark t) π) :
    ∃ f : s → Y, Function.Injective f ∧ ∀ x : s, 0 < π (x,f x) := by
  let R (x : s) := univ.filter (fun y => 0 < π (x,y))
  have hall (u : Finset s) : u.card ≤ (u.biUnion R).card := by
    let v := u.biUnion R
    have hr (x : s) (hx : x ∈ u) : ∑ y ∈ v, π (x,y) = 1 := by
      have he : ∑ y ∈ v, π (x,y) = ∑ y, π (x,y) := by
        apply sum_subset (subset_univ _)
        intro y _ hy
        exact le_antisymm (le_of_not_gt fun h =>
          hy (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem_univ _,h⟩⟩)) (hj.nn _)
      rw [he,hj.row]
      simp [mark,x.property]
    have hc (y : Y) : ∑ x ∈ u, π (x,y) ≤ 1 := by
      have he : ∑ x ∈ u, π (x,y) = ∑ x ∈ u.image Subtype.val, π (x,y) :=
        (sum_image (f := fun x => π (x,y)) Subtype.val_injective.injOn).symm
      rw [he]
      apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => hj.nn _))
      rw [hj.col]
      unfold mark
      split <;> norm_num
    have ht : ∑ x ∈ u, ∑ y ∈ v, π (x,y) ≤ ∑ _y ∈ v, (1:ℝ) := by
      rw [sum_comm]
      exact sum_le_sum fun y _ => hc y
    rw [sum_congr rfl hr] at ht
    simpa [v] using ht
  obtain ⟨f,hf,he⟩ := (all_card_le_biUnion_card_iff_existsInjective' R).mp hall
  exact ⟨f,hf,fun x => (mem_filter.mp (he x)).2⟩

theorem matching (hj : Joint (mark s) (mark t) π) (hc : s.card = t.card) :
    ∃ a : Finset (X × Y), Single a ∧ rows a = s ∧ cols a = t ∧ Within a π := by
  obtain ⟨f,hf,he⟩ := representatives hj
  let g (x : s) : X × Y := (x,f x)
  let a := univ.image g
  have ha : a.card = s.card := by
    rw [show a = univ.image g from rfl,card_image_of_injective]
    · simp
    exact fun x y h => Subtype.ext (congrArg Prod.fst h)
  have hr : rows a = s := by
    ext x
    simp [rows,a,g]
  have hl : cols a = univ.image f := by simp [cols,a,g,image_image,Function.comp_def]
  have ht : cols a = t := by
    rw [hl]
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨x,_,rfl⟩ := mem_image.mp hy
      exact mark_pos.mp ((he x).trans_le (hj.le_col _ _))
    rw [card_image_of_injective _ hf]
    simp [hc]
  refine ⟨a,⟨by rw [hr,ha],by rw [ht,ha,hc]⟩,hr,ht,?_⟩
  intro z hz
  obtain ⟨x,_,rfl⟩ := mem_image.mp hz
  exact he x


end Mettapedia.Combinatorics.WitnessRigidity.UniformTransport
