import Mettapedia.Combinatorics.WitnessRigidity.ProfileLiftGraph

/-!
# Reading labels on a lifted walk
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ProfileLift
open Finset DynamicCover Profile ColourBias TreeBias BranchCount
open scoped Classical

variable {A R : Type} {n m : ℕ}

namespace Base

variable [DecidableEq A] (S : Base A) (T : Tree R (n+2))

theorem child {x y z : A × R} : z ∈ children (S.lift T) x y ↔
    z ≠ x ∧ z ∈ (S.lift T).adj y :=
  @Finset.mem_erase _ (fun _ _ => Classical.propDecidable _) _ _ _

theorem walk {x y z : A × R} {i : Colour}
    (c : Cone (S.lift T) x y m z) (e : S.hop T x i = y) :
    ∃ l, Reduced (i::l) ∧ l.length ≤ m ∧ follow T.gen y.2 l = z.2 := by
  induction c generalizing i with
  | here => exact ⟨[],by simp [Reduced],Nat.zero_le _,rfl⟩
  | @next x y m w z h _ ih =>
    obtain ⟨ne,mem⟩ := (S.child T).mp h
    obtain ⟨j,_,hj⟩ := (S.member T).mp mem
    have diff : i ≠ j := by
      rintro rfl
      apply ne
      rw [← hj,← e,S.twice]
    obtain ⟨l,r,le,f⟩ := ih hj
    refine ⟨j::l,reduced_cons.mpr ⟨diff,r⟩,Nat.succ_le_succ le,?_⟩
    rw [← hj] at f
    exact f

theorem clear : Clear (S.lift T) n := by
  intro x y h c
  obtain ⟨i,_,e⟩ := (S.member T).mp ((S.lift T).rev h)
  obtain ⟨l,r,le,f⟩ := S.walk T c e
  have eq := T.free x.2 (i::l) r (by rw [List.length_cons]; omega) (by rwa [← e] at f)
  contradiction

theorem following (x : A × R) (i : Colour) :
    children (S.lift T) (S.hop T x i) x =
      ((S.ports x.1).erase i).image (S.hop T x) := by
  ext y
  rw [S.child,S.member,mem_image]
  constructor
  · rintro ⟨ne,j,hj,rfl⟩
    exact ⟨j,mem_erase.mpr ⟨fun eq => ne (congrArg _ eq),hj⟩,rfl⟩
  rintro ⟨j,hj,rfl⟩
  exact ⟨fun eq => (mem_erase.mp hj).1 (S.unique T x eq),j,(mem_erase.mp hj).2,rfl⟩

end Base

end Mettapedia.Combinatorics.WitnessRigidity.ProfileLift
