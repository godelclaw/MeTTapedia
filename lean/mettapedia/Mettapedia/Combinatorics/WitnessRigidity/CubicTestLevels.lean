import Mettapedia.Combinatorics.WitnessRigidity.CubicTestPlanes

/-!
# Three directions with multiplicities differing by at most one
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CubicTest
open Finset
open scoped Classical

variable {I : Type*} {a b c d : Probe I} {s t u : Finset I}
variable {w f g : I → ℚ} {L : List (Probe I)} {i j k : I}

structure Levels (a : Probe I) (s : Finset I) (d : ℕ) where
  x : ℚ
  y : ℚ
  z : ℚ
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z
  image : s.image a.height = {x,y,z}
  fx : (fiber a s x).card = d
  fy : (fiber a s y).card = d
  fz : (fiber a s z).card + 1 = d

theorem levels (flat : Flat a s) {d : ℕ} (size : s.card + 1 = 3*d) (big : 2 ≤ d)
    (limit : ∀ x, (fiber a s x).card ≤ d) : Nonempty (Levels a s d) := by
  have eq : s.card = ∑ x ∈ s.image a.height, (fiber a s x).card :=
    card_eq_sum_card_fiberwise (f := a.height) (fun i m => mem_image_of_mem _ m)
  have low : 3 ≤ (s.image a.height).card := by
    by_contra! h
    have le : s.card ≤ 2*d := by
      rw [eq]
      apply le_trans (sum_le_sum (g := fun _ => d) (fun x _ => limit x))
      rw [sum_const,nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ (by simpa using Nat.le_of_lt_succ h)
    omega
  obtain ⟨x,y,z,xy,xz,yz,im⟩ := card_eq_three.mp (le_antisymm (a.cap s flat) low)
  rw [im,sum_insert (by simp [xy,xz]),sum_insert (by simp [yz]),sum_singleton] at eq
  have hx := limit x
  have hy := limit y
  have hz := limit z
  by_cases xs : (fiber a s x).card < d
  · exact ⟨y,z,x,yz,xy.symm,xz.symm,by rw [im];ext; simp;tauto,by omega,by omega,by omega⟩
  by_cases ys : (fiber a s y).card < d
  · exact ⟨x,z,y,xz,xy,yz.symm,by rw [im];ext; simp;tauto,by omega,by omega,by omega⟩
  exact ⟨x,y,z,xy,xz,yz,im,by omega,by omega,by omega⟩

theorem triple_levels (p : Costs s [a,b,c]) (five : s.card = 5) : Nonempty (Levels a s 2) :=
  levels (plane p five) (by omega) le_rfl (p.frequency two five.le)

def Levels.flip {d : ℕ} (l : Levels a s d) : Levels a s d :=
  ⟨l.y,l.x,l.z,l.xy.symm,l.yz,l.xz,by rw [l.image,insert_comm],l.fy,l.fx,l.fz⟩

end Mettapedia.Combinatorics.WitnessRigidity.CubicTest
