import Mettapedia.Combinatorics.WitnessRigidity.TriggerExtremal

/-!
# Counting a ternary family one coordinate at a time
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger.Rigidity
open Finset
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {S T U E F : Finset I} {i j : I}
variable {x y : Pair I} {X Y : Finset (Pair I)} {a b : Option Bool}

def cube (S : Finset I) : Finset (Pair I) :=
  univ.filter fun x => ∀ j, j ∉ S → x j = none

theorem mem_cube : x ∈ cube S ↔ ∀ j, j ∉ S → x j = none := by simp [cube]

theorem mono_cube (h : S ⊆ T) : cube S ⊆ cube T :=
  fun _ hx => mem_cube.mpr fun j hj => mem_cube.mp hx j (mt (@h j) hj)

theorem active_in (hx : x ∈ cube S) : active x ⊆ S := by
  intro j hj
  by_contra hn
  simpa [mem_cube.mp hx j hn] using mem_active.mp hj

theorem mem_passive : i ∈ passive x ↔ x i = some false := by simp [passive]

theorem passive_in (hx : x ∈ cube S) : passive x ⊆ S := by
  intro j hj
  by_contra hn
  simpa [mem_cube.mp hx j hn] using mem_passive.mp hj

theorem paint_in (he : E ⊆ S) (hf : F ⊆ S) : paint E F ∈ cube S := by
  refine mem_cube.mpr fun j hj => ?_
  simp [paint,mt (@he j) hj,mt (@hf j) hj]

def put (i : I) (a : Option Bool) (x : Pair I) := Function.update x i a

omit [Fintype I] in
@[simp] theorem put_at : put i a x i = a := Function.update_self _ _ _
omit [Fintype I] in
theorem put_other (h : j ≠ i) : put i a x j = x j := Function.update_of_ne h _ _

theorem put_in (hx : x ∈ cube S) (i : I) (a : Option Bool) :
    put i a x ∈ cube (insert i S) := by
  refine mem_cube.mpr fun j hj => ?_
  rw [mem_insert,not_or] at hj
  rw [put_other hj.1,mem_cube.mp hx _ hj.2]

theorem clear_in (hx : x ∈ cube (insert i S)) : put i none x ∈ cube S := by
  refine mem_cube.mpr fun j hj => ?_
  by_cases he : j = i
  · simp [he]
  rw [put_other he,mem_cube.mp hx _ (by simp [he,hj])]

omit [Fintype I] in
theorem put_same (i : I) (x : Pair I) : put i (x i) x = x := Function.update_eq_self _ _

omit [Fintype I] in
@[simp] theorem put_put : put i a (put i b x) = put i a x := by simp [put]

def mark (p : Prop) : ℕ := if p then 1 else 0

def tally (S : Finset I) (P : Pair I → Prop) := ((cube S).filter P).card

def line (P : Pair I → Prop) (i : I) (x : Pair I) :=
  mark (P (put i none x)) + mark (P (put i (some true) x)) + mark (P (put i (some false) x))

theorem as_sum (S : Finset I) (P : Pair I → Prop) :
    tally S P = ∑ x ∈ cube S, mark (P x) := by
  simp [mark,tally,sum_boole]

theorem count_lines (hi : i ∉ S) (P : Pair I → Prop) :
    tally (insert i S) P = ∑ x ∈ cube S, line P i x := by
  let f (z : Pair I × Option Bool) := put i z.2 z.1
  let W := cube S ×ˢ (univ : Finset (Option Bool))
  have he : cube (insert i S) = W.image f := by
    refine Subset.antisymm (fun x hx => mem_image.mpr
      ⟨(put i none x,x i),mem_product.mpr ⟨clear_in hx,mem_univ _⟩,?_⟩) ?_
    · simp [f,put_same]
    exact image_subset_iff.mpr fun z hz => put_in (mem_product.mp hz).1 _ _
  have hinj : Set.InjOn f W := by
    rintro ⟨x,a⟩ hx ⟨y,b⟩ hy h
    change put i a x = put i b y at h
    refine Prod.ext (funext fun j => ?_) (by simpa using congrFun h i)
    by_cases hj : j = i
    · subst j
      exact (mem_cube.mp (mem_product.mp hx).1 _ hi).trans
        (mem_cube.mp (mem_product.mp hy).1 _ hi).symm
    exact (put_other hj).symm.trans ((congrFun h j).trans (put_other hj))
  rw [as_sum,he,sum_image hinj]
  unfold W
  rw [sum_product]
  have hu : (univ : Finset (Option Bool)) = {none,some true,some false} := by
    decide
  simp [hu,f,line,add_assoc]

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger.Rigidity
