import Mettapedia.Combinatorics.WitnessRigidity.CubicTestProjection

/-!
# Two heavy letters determine a word and isolate its coefficient
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CubicTest
open Finset
open scoped Classical

variable {I : Type*} {a b c d : Probe I} {s t u : Finset I}
variable {w f g : I → ℚ} {L : List (Probe I)} {i j k : I}

theorem cell (p : Costs s [a,b,c]) (five : s.card = 5)
    (l : Levels a s 2) (m : Levels b s 2) :
    ∃ i ∈ s, a.height i = l.x ∧ b.height i = m.x := by
  have h : m.x ∈ (s \ fiber a s l.y).image b.height := by
    rw [show l.y = l.flip.x from rfl, (projection p five l.flip).2, m.image]
    exact mem_insert_self _ _
  obtain ⟨i,hi,e⟩ := mem_image.mp h
  obtain ⟨hs,out⟩ := mem_sdiff.mp hi
  refine ⟨i,hs,?_,e⟩
  apply (l.trichotomy hs).resolve_right
  rintro (eq | eq)
  · exact out (mem_filter.mpr ⟨hs,eq⟩)
  exact m.xz (e.symm.trans ((aligned p five l m hs).mp eq))

theorem Exact.pick (e : Exact s w [a,b,c]) {x y z : ℚ} (hi : i ∈ s)
    (kill : ∀ j ∈ s, j ≠ i → a.height j = x ∨ b.height j = y ∨ c.height j = z) :
    w i * ((a.height i - x) * ((b.height i - y) * (c.height i - z))) = 1 := by
  have eq := e _ ⟨_,_,a.shift x,⟨_,_,b.shift y,⟨_,_,c.shift z,rfl,rfl⟩,rfl⟩,rfl⟩
  simp only [Pi.mul_apply,mul_one] at eq
  rw [sum_eq_single_of_mem i hi] at eq
  · exact eq
  intro j hj ne
  rcases kill j hj ne with d | d | d <;> simp [d]

theorem isolate (e : Exact s w [a,b,c]) (five : s.card = 5)
    (l : Levels a s 2) (m : Levels b s 2) (n : Levels c s 2)
    (hi : i ∈ s) (x : a.height i = l.x) (y : b.height i = m.x) :
    w i * ((a.height i - l.y) * ((b.height i - m.y) * (c.height i - n.z))) = 1 := by
  apply e.pick hi
  intro j hj ne
  have p : Costs s [a,b,c] := ⟨w,e⟩
  by_cases z : c.height j = n.z
  · exact .inr (.inr z)
  have az := mt (aligned p.left five l n hj).mp z
  have bz := mt (aligned p.swap.left five m n hj).mp z
  rcases l.trichotomy hj with hx | hx | hx
  · rcases m.trichotomy hj with hy | hy | hy
    · exact (ne (unique p five hj hi (hx.trans x.symm) (hy.trans y.symm))).elim
    · exact .inr (.inl hy)
    exact (bz hy).elim
  · exact .inl hx
  exact (az hx).elim

end Mettapedia.Combinatorics.WitnessRigidity.CubicTest
