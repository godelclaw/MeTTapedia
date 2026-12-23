import Mettapedia.Combinatorics.WitnessRigidity.UniformTransportThreshold

/-!
# Pricing one matching between two lists without repetitions
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.UniformTransport
open Finset JointTest TreeTransport
open scoped Classical


variable {X Y : Type*} [Fintype X] [Fintype Y] {m : ℕ}

def labels (x : Fin m → X) := univ.image x

omit [Fintype X] in
theorem label_exists {x : Fin m → X} {z : X} (h : 0 < uniform (labels x) z) :
    ∃ i, x i = z := by
  obtain ⟨i,_,he⟩ := mem_image.mp (uniform_pos.mp h)
  exact ⟨i,he⟩

omit [Fintype X] in
theorem label_card {x : Fin m → X} (hx : Function.Injective x) :
    (labels x).card = m := by simp [labels,card_image_of_injective _ hx]

theorem label_law {x : Fin m → X} (hx : Function.Injective x) (hm : 0 < m) :
    Law (uniform (labels x)) := uniform_law (card_pos.mp (by rw [label_card hx]; exact hm))

theorem pair_list {x : Fin m → X} {y : Fin m → Y}
    (hx : Function.Injective x) (hy : Function.Injective y) (hm : 0 < m)
    (d : X → Y → ℝ) :
    (m : ℝ) * value (uniform (labels x)) (uniform (labels y)) d ≤
      ∑ i, d (x i) (y i) := by
  let z := fun i => (x i,y i)
  have hz : Function.Injective z := fun _ _ he => hx (congrArg Prod.fst he)
  have hr : rows (labels z) = labels x := by simp [rows,labels,z,image_image,Function.comp_def]
  have hc : cols (labels z) = labels y := by simp [cols,labels,z,image_image,Function.comp_def]
  have hs : Single (labels z) :=
    ⟨by rw [hr,label_card hx,label_card hz],by rw [hc,label_card hy,label_card hz]⟩
  have hj := hs.joint
  rw [hr,hc] at hj
  have hj' := scale hj (a := (m:ℝ)⁻¹) (by positivity)
  have hh : Joint (uniform (labels x)) (uniform (labels y)) (uniform (labels z)) := by
    simpa only [uniform,label_card hx,label_card hy,label_card hz] using hj'
  apply le_trans (mul_le_mul_of_nonneg_left (value_le (label_law hx hm) (label_law hy hm) hh d)
    (by positivity))
  have hl := block_unit (labels z) d (card_pos.mp (by rw [label_card hz]; exact hm))
  rw [label_card hz,cost_mark] at hl
  rw [hl]
  unfold labels
  convert (sum_image (s := univ) (f := fun z : X × Y => d z.1 z.2) hz.injOn).le using 1
  congr 2
  exact Subsingleton.elim _ _

omit [Fintype X] in
theorem relabel (x : Fin m → X) (σ : Equiv.Perm (Fin m)) :
    labels (x ∘ σ) = labels x := by
  ext i
  simp only [labels,mem_image,mem_univ,true_and,Function.comp_apply]
  exact ⟨fun ⟨j,h⟩ => ⟨σ j,h⟩,fun ⟨j,h⟩ => ⟨σ.symm j, by simpa using h⟩⟩


end Mettapedia.Combinatorics.WitnessRigidity.UniformTransport
