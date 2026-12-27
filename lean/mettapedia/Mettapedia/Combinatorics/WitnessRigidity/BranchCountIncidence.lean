import Mettapedia.Combinatorics.WitnessRigidity.BranchCountGrowth

/-!
# Splitting a walk at a site controls how many tests can read that site
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BranchCount
open Finset DynamicCover Profile ColourBias TreeBias
open scoped Classical

variable {V : Type*} {m n : ℕ}

variable {G : Net V} {u v w : V} {m : ℕ} {p : V → V → ℝ} {a B : ℝ}

variable [Fintype V]

noncomputable def through (G : Net V) (v : V) (m : ℕ) :=
  (tails G [] (m+1)).filter fun l => v ∈ l

noncomputable def pieces (G : Net V) (v : V) (m i : ℕ) :=
  tails G [v] i ×ˢ tails G [v] (m-i)

def join (v : V) (x : List V × List V) := x.1.reverse ++ v :: x.2

theorem cover : through G v m ⊆ (range (m+1)).biUnion fun i =>
    (pieces G v m i).image (join v) := by
  intro l mem
  obtain ⟨hl,hit⟩ := mem_filter.mp mem
  obtain ⟨s,t,rfl⟩ := List.append_of_mem hit
  obtain ⟨size,path⟩ := mem_tails.mp hl
  change Trail G (s ++ v::t) at path
  simp only [List.length_append,List.length_cons] at size
  have left : Trail G (v::s.reverse) := by
    have h := path.reverse
    rw [List.reverse_append,List.reverse_cons,List.append_assoc,List.singleton_append] at h
    exact h.suffix
  have right : Trail G (v::t) := path.suffix
  refine mem_biUnion.mpr ⟨s.length,mem_range.mpr (by omega),mem_image.mpr
    ⟨(s.reverse,t),mem_product.mpr ⟨mem_tails.mpr ⟨List.length_reverse,left⟩,
      mem_tails.mpr ⟨show t.length = m-s.length by omega,right⟩⟩,by simp [join]⟩⟩

theorem Growth.incidence (h : Growth G p a B) (v : V) (m : ℕ) :
    ((through G v m).card : ℝ) ≤ (m+1:ℝ) * (a^m * B^2) := by
  have split (i) (hi : i ∈ range (m+1)) :
      ((pieces G v m i).card : ℝ) ≤ a^m * B^2 := by
    have bound := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [pieces,card_product,Nat.cast_mul]
    have s := h.ray v i
    have le := mul_le_mul s (h.ray v (m-i)) (Nat.cast_nonneg _)
      ((Nat.cast_nonneg _).trans s)
    rwa [mul_mul_mul_comm,← pow_add,Nat.add_sub_of_le bound,← sq] at le
  have le := merge (s := range (m+1)) (t := through G v m)
    (f := pieces G v m) (g := fun _ => join v) (b := fun _ => a^m * B^2)
    (cover (G := G) (v := v) (m := m)) split
  simpa using le

end Mettapedia.Combinatorics.WitnessRigidity.BranchCount
