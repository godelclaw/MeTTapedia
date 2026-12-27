import Mettapedia.Combinatorics.WitnessRigidity.CubicTestIntrinsic

/-!
# An eight-term expansion would have to use several planes in each block
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CubicTest
open Finset
open scoped Classical

variable {I : Type*} {a b c d : Probe I} {s t u : Finset I}
variable {w f g : I → ℚ} {L : List (Probe I)} {i j k : I}

theorem exclude_flat (p : Costs s [a,b,c,d]) (small : s.card ≤ 8) : ¬Flat a s := by
  intro flat
  have eight : s.card = 8 := by
    have low := p.succ three
    by_contra ne
    have six := flat.size (p.frequency (d := 2) three (by omega))
    have cap := flat.size (p.frequency (d := 1) three (by omega))
    omega
  obtain ⟨l⟩ := levels flat (d := 3) (by omega) (by decide) (p.frequency three small)
  obtain ⟨w,e⟩ := p
  have reduce (x : ℚ) : Exact (s \ fiber a s x) (w * fun i => a.height i - x) [b,c,d] :=
    e.tail (a.shift x) (fun _ m => sub_eq_zero.mpr (mem_filter.mp m).2)
  have size (x : ℚ) (count : (fiber a s x).card = 3) : (s \ fiber a s x).card = 5 := by
    rw [card_sdiff_of_subset (fiber_sub _ _ _),count,eight]
  have sub (x : ℚ) (diff : x ≠ l.z) : fiber a s l.z ⊆ s \ fiber a s x := by
    intro i hi
    obtain ⟨m,h⟩ := mem_filter.mp hi
    exact mem_sdiff.mpr ⟨m,fun u => diff ((mem_filter.mp u).2.symm.trans h)⟩
  have many := l.fz
  obtain ⟨i,_,eq,ne⟩ := shared (reduce l.x) (reduce l.y) (size _ l.fx) (size _ l.fy)
    (by omega : 2 ≤ (fiber a s l.z).card) (sub _ l.xz) (sub _ l.yz)
  simp only [Pi.mul_apply] at eq ne
  exact l.xy (sub_right_inj.mp (mul_left_cancel₀ (left_ne_zero_of_mul ne) eq))

theorem exclude_small (p : Costs s [a,b,c,d]) (small : s.card ≤ 8) : s.card = 8 := by
  have low := p.succ three
  obtain ⟨t,sub,size,kill⟩ := two_among_four a (s := s) (by omega)
  have cap := p.bound sub kill three
  have eq : (s \ t).card = s.card - 2 := by rw [card_sdiff_of_subset sub,size]
  by_contra ne
  have flat := plane (p.drop kill) (by omega)
  have le := p.swap.max_flat (d := 1) three (by omega) sdiff_subset flat
    (exclude_flat p.swap small)
  omega

end Mettapedia.Combinatorics.WitnessRigidity.CubicTest
