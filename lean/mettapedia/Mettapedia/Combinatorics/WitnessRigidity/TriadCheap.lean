import Mettapedia.Combinatorics.WitnessRigidity.TriadRobust

/-!
# A successful triangle with bounded incidence
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Triad

open Lift

variable {I X V : Type*} [DecidableEq I] [Fintype I] [Zero X] [AddCommGroup V] [Module F V]
  {v : X → V} {S : I → X → Prop} {B : Finset (Finset I)} {d : ℕ}

theorem low_triangle (three : ∀ t ∈ B, #t = 3)
    (many : Rich v S (#(heavy B d)+d+2)) :
    ∃ (i j k : I) (x y z : X), i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      S i x ∧ S j y ∧ S k z ∧ Free (v x) (v y) (v z) ∧ {i,j,k} ∉ B ∧
      #(star B i) ≤ d ∧ #(star B j) ≤ d ∧ #(star B k) ≤ d := by
  let C := heavy B d
  have cheap {i : I} (n : i ∉ C) : #(star B i) ≤ d := by simpa [C,heavy] using n
  obtain ⟨i,a,x,s,p⟩ := many C (by unfold C; omega) 0 0
  obtain ⟨j,b,y,t,r⟩ := many (insert i C) (by
    have := card_insert_le i C
    change _ ≤ #C+d+2
    omega) x x
  rw [mem_insert,not_or] at b
  have non (w : Finset I) (u : w ∈ star B i) : ¬w ⊆ {i,j} := by
    intro inc
    have g := card_le_card inc
    rw [three _ (mem_filter.mp u).1,card_insert_of_notMem (by simp [Ne.symm b.1]),card_singleton] at g
    omega
  obtain ⟨D,siz,miss,hit⟩ := cover _ non
  have sz : #(insert i (insert j (C ∪ D))) ≤ #(heavy B d)+d+2 := by
    have := card_insert_le i (insert j (C ∪ D))
    have := card_insert_le j (C ∪ D)
    have := card_union_le C D
    have := cheap a
    change _ ≤ #C+d+2
    omega
  obtain ⟨k,c,z,u,f⟩ := many _ sz x y
  simp only [mem_insert,mem_union,not_or] at c
  refine ⟨i,j,k,x,y,z,Ne.symm b.1,Ne.symm c.1,Ne.symm c.2.1,s,t,u,?_,?_,cheap a,cheap b.2,
    cheap c.2.2.1⟩
  · intro l m n g
    obtain ⟨hy,hz⟩ := duo r f _ _ _ g
    exact ⟨p 0 0 l (by simpa [hy,hz] using g),hy,hz⟩
  intro bad
  obtain ⟨w,mem,inside⟩ := hit {i,j,k} (mem_filter.mpr ⟨bad,by simp⟩)
  simp only [mem_insert,mem_singleton] at mem
  rcases mem with rfl|rfl|rfl
  · exact miss _ (by simp) inside
  · exact miss _ (by simp) inside
  exact c.2.2.2 inside

end Triad
end Mettapedia.Combinatorics.WitnessRigidity
