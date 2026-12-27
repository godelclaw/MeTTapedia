import Mettapedia.Combinatorics.WitnessRigidity.CubicTestPermute

/-!
# A test may remove one direction or any pair from different planes
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CubicTest
open Finset
open scoped Classical

variable {I : Type*} {a b c d : Probe I} {s t u : Finset I}
variable {w f g : I → ℚ} {L : List (Probe I)} {i j k : I}

def fiber (a : Probe I) (s : Finset I) (x : ℚ) := s.filter (fun i => a.height i = x)

theorem Flat.inc (p : Flat a s) (sub : t ⊆ s) : Flat a t :=
  fun i hi j hj => p i (sub hi) j (sub hj)

theorem Flat.join (p : Flat a s) (q : Flat a t) (hi : i ∈ s) (hj : i ∈ t) :
    Flat a (s ∪ t) := by
  have eq (j) (m : j ∈ s ∪ t) : a.tag j = a.tag i :=
    (mem_union.mp m).elim (fun h => p _ h i hi) (fun h => q _ h i hj)
  exact fun _ h _ g => (eq _ h).trans (eq _ g).symm

theorem fiber_sub (a : Probe I) (s : Finset I) (x : ℚ) : fiber a s x ⊆ s :=
  filter_subset _ _

theorem Kill.level (a : Probe I) (s : Finset I) (x : ℚ) : Kill a (fiber a s x) :=
  ⟨_,a.shift x,fun _ m => sub_eq_zero.mpr (mem_filter.mp m).2⟩

theorem Kill.single (a : Probe I) (i : I) : Kill a {i} :=
  ⟨_,a.shift (a.height i),by simp⟩

theorem Kill.cross (ne : a.tag i ≠ a.tag j) : Kill a {i,j} := by
  obtain ⟨f,h,e,d⟩ := a.separate _ _ ne
  exact ⟨f,h,by simp [e,d]⟩

theorem Kill.extra (ne : a.tag i ≠ a.tag j) (p : Flat a s) (hi : i ∈ s) :
    Kill a (insert j (fiber a s (a.height i))) := by
  obtain ⟨f,h,e,d⟩ := a.separate _ _ ne
  refine ⟨f,h,?_⟩
  intro l m
  rcases mem_insert.mp m with rfl | m
  · exact d
  obtain ⟨hl,eq⟩ := mem_filter.mp m
  have line := a.flat f h l i (p l hl i hi)
  rwa [e,eq,sub_self,sub_zero] at line

theorem Flat.size (p : Flat a s) {d : ℕ}
    (cap : ∀ x, (fiber a s x).card ≤ d) : s.card ≤ 3*d := by
  have eq : s.card = ∑ x ∈ s.image a.height, (fiber a s x).card :=
    card_eq_sum_card_fiberwise (f := a.height) (fun i m => mem_image_of_mem _ m)
  rw [eq]
  calc
    _ ≤ ∑ _x ∈ s.image a.height, d := sum_le_sum fun i _ => cap i
    _ ≤ 3*d := by
      rw [sum_const,nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ (a.cap s p)

end Mettapedia.Combinatorics.WitnessRigidity.CubicTest
