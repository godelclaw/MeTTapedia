import Mettapedia.Combinatorics.WitnessRigidity.TaggedWitnessProduct

/-!
# Restrictions of a table with repetition and zero rows or columns
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TableRestriction
open Finset Priced TaggedWitness Profile
open scoped Classical

variable {W X U Y P : Type*} {R : W → X → Prop} {S : U → Y → Prop}
variable {V Z : Type*} {T : V → Z → Prop}

def Below (R : W → X → Prop) (S : U → Y → Prop) :=
  ∃ (f : W → U) (g : X → Y) (a : W → Prop) (b : X → Prop),
    ∀ w x, R w x ↔ a w ∧ b x ∧ S (f w) (g x)

def Same (R : W → X → Prop) (S : U → Y → Prop) := Below R S ∧ Below S R

theorem plain (f : W → U) (g : X → Y) (h : ∀ w x, R w x ↔ S (f w) (g x)) :
    Below R S := ⟨f,g,fun _ => True,fun _ => True,by simp [h]⟩

theorem reindex (f : W → U) (g : X → Y) (ff : Function.Surjective f)
    (gg : Function.Surjective g) (h : ∀ w x, R w x ↔ S (f w) (g x)) :
    Same R S := by
  obtain ⟨i,hi⟩ := ff.hasRightInverse
  obtain ⟨j,hj⟩ := gg.hasRightInverse
  exact ⟨plain _ _ h,plain i j (fun u y => by rw [h,hi u,hj y])⟩

theorem Below.trans (h : Below R S) (k : Below S T) : Below R T := by
  obtain ⟨f,g,a,b,h⟩ := h
  obtain ⟨i,j,c,d,k⟩ := k
  exact ⟨i ∘ f,j ∘ g,fun w => a w ∧ c (f w),fun x => b x ∧ d (g x),
    fun w x => by simp only [Function.comp_apply,h,k]; tauto⟩

theorem Same.trans (h : Same R S) (k : Same S T) : Same R T :=
  ⟨h.1.trans k.1,k.2.trans h.2⟩

theorem Same.symm (h : Same R S) : Same S R := ⟨h.2,h.1⟩

theorem Below.count [Fintype W] [Fintype U] (h : Below R S) : distinct R ≤ distinct S := by
  obtain ⟨f,g,a,b,h⟩ := h
  let restrict := fun (q : Y → Prop) x => b x ∧ q (g x)
  have sub : rows R ⊆ (rows S).image restrict := by
    intro q hq
    obtain ⟨w,⟨x,hx⟩,rfl⟩ := mem_rows.mp hq
    obtain ⟨hw,_,hit⟩ := (h w x).mp hx
    refine mem_image.mpr ⟨S (f w),mem_rows.mpr ⟨_,⟨_,hit⟩,rfl⟩,?_⟩
    funext y
    simp [restrict,h,hw]
  exact (card_le_card sub).trans card_image_le

theorem Same.count [Fintype W] [Fintype U] (h : Same R S) : distinct R = distinct S :=
  le_antisymm h.1.count h.2.count

variable [Fintype W] [Fintype X] [Fintype Y]

theorem Below.rank (h : Below R S) (K : Type*) [Field K] :
    (table K R).rank ≤ (table K S).rank := by
  obtain ⟨f,g,a,b,h⟩ := h
  let A := Matrix.diagonal (fun w => if a w then (1:K) else 0)
  let B := Matrix.diagonal (fun x => if b x then (1:K) else 0)
  let M := (table K S).submatrix f g
  have eq : table K R = A * M * B := by
    ext w x
    simp only [A,B,Matrix.mul_diagonal,Matrix.diagonal_mul]
    by_cases hw : a w <;> by_cases hx : b x <;> simp [M,table,h,hw,hx]
  rw [eq]
  exact (Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_mul_le_right _ _).trans (Matrix.rank_submatrix_le _ _ _))

theorem Same.rank [Fintype U] (h : Same R S) (K : Type*) [Field K] :
    (table K R).rank = (table K S).rank :=
  le_antisymm (h.1.rank K) (h.2.rank K)

end Mettapedia.Combinatorics.WitnessRigidity.TableRestriction
