import Mettapedia.Combinatorics.WitnessRigidity.TriadPlane

/-!
# Greedy selection of three readings from different sites
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Triad

open Lift

variable {I X V : Type*} [Zero X] [AddCommGroup V] [Module F V]

def Flat (v : X → V) (S : I → X → Prop) := ∃ (C : Finset I) (r s : X), #C ≤ 2 ∧
  ∀ i ∉ C, ∀ x, S i x → ∃ a b : F, v x = a • v r + b • v s

def Tall (v : X → V) (S : I → X → Prop) :=
  ∃ (i j k : I) (x y z : X), i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    S i x ∧ S j y ∧ S k z ∧ Free (v x) (v y) (v z)

theorem split (v : X → V) (S : I → X → Prop) : Flat v S ∨ Tall v S := by
  classical
  by_cases a : ∃ i x, S i x ∧ v x ≠ 0
  swap
  · push Not at a
    exact .inl ⟨∅,0,0,by simp,fun i _ x r => ⟨0,0,by simp [a i x r]⟩⟩
  obtain ⟨i,x,p,f⟩ := a
  by_cases b : ∃ j y, j ≠ i ∧ S j y ∧ Outside (v x) (v x) (v y)
  swap
  · push Not at b
    left
    refine ⟨{i},x,x,by simp,fun j n y q => ?_⟩
    exact not_not.mp (mt outside.mpr (b j y (by simpa using n) q))
  obtain ⟨j,y,ne,q,g⟩ := b
  by_cases c : ∃ k z, k ≠ i ∧ k ≠ j ∧ S k z ∧ Outside (v x) (v y) (v z)
  swap
  · push Not at c
    left
    refine ⟨{i,j},x,y,by simp [ne.symm],fun k n z r => ?_⟩
    simp at n
    exact not_not.mp (mt outside.mpr (c k z n.1 n.2 r))
  obtain ⟨k,z,a,b,r,h⟩ := c
  right
  refine ⟨i,j,k,x,y,z,ne.symm,a.symm,b.symm,p,q,r,fun u t w e => ?_⟩
  obtain ⟨a,b⟩ := duo g h _ _ _ e
  exact ⟨(smul_eq_zero_iff_left f).mp (by simpa [a,b] using e),a,b⟩

end Triad
end Mettapedia.Combinatorics.WitnessRigidity
