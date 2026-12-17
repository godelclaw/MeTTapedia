import Mettapedia.Combinatorics.WitnessRigidity.TriadBound
import Mettapedia.Combinatorics.WitnessRigidity.TriadLoss

/-!
# Witnesses forced off the correcting line in exact projections
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Triad

open Lift

open PairShift
variable {I Y Z : Type*} [DecidableEq I] [AddCommGroup Y] [Module F Y]
  [AddCommGroup Z] [Module F Z] {q : Point I Z → Y} {L : I → F → F → Z}
variable [Fintype I]

def Fails (q : Point I Z → Y) (L : I → F → F → Z) (E : Z) (t : Finset I) : Prop :=
  ∃ (i j k : I) (x y z : Point I Z), i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ {i,j,k} = t ∧
    (block L i).mem x ∧ (block L j).mem y ∧ (block L k).mem z ∧
    ¬Can q (vertical I Z E) (x+y+z)

noncomputable def failures (q : Point I Z → Y) (L : I → F → F → Z) (E : Z) :=
  by classical exact univ.filter (Fails q L E)

omit [Module F Y] in
theorem failed {t : Finset I} {E : Z} : t ∈ failures q L E ↔ Fails q L E t := by
  classical
  simp [failures]

variable [Module.Finite F Y]

theorem escapes {K : Type*} [Fintype K] {p : Point I (Vec K) → Y}
    (h : Quadratic p) (e : p 0 = 0) (exactly : Exact p)
    (w : I → F → F → Vec K) (E : Vec K)
    (ok : ∀ i a b, a ≠ 0 → p (atSite w i a b) = 0)
    (pair : ∀ i j, i ≠ j → ∀ a b c d : F, a ≠ 0 → c ≠ 0 →
      ∃ s : F, p (atSite w i a b + atSite w j c d + s • vertical I (Vec K) E) = 0) :
    2 * (Fintype.card I - (Fintype.card K + 18))^2 ≤ 27 * #(failures p w E) := by
  rw [← finrank_pi F (ι := K)]
  apply losses h e (fun x z => (exactly ..).mp ⟨_,z⟩) (E := E) (L := w)
  · constructor
    · intro i x t
      obtain ⟨a,b,r,_,rfl⟩ := member t
      exact ok _ _ _ r
    intro i j ij x t y s
    obtain ⟨a,b,r,_,rfl⟩ := member t
    obtain ⟨c,d,l,_,rfl⟩ := member s
    exact pair _ _ ij _ _ _ _ r l
  · intro t g
    obtain ⟨i,j,k,_,_,_,a,b,c,rfl,_⟩ := failed.mp g
    simp [a,b,c]
  intro i j k ij ik jk g x a y b z c
  by_contra ne
  exact g (failed.mpr ⟨i,j,k,x,y,z,ij,ik,jk,rfl,a,b,c,ne⟩)

end Triad
end Mettapedia.Combinatorics.WitnessRigidity
