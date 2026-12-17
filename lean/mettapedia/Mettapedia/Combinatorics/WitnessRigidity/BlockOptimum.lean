import Mettapedia.Combinatorics.WitnessRigidity.BlockCost
import Mettapedia.Combinatorics.WitnessRigidity.RectangularTests

/-!
# The exact price of a prescribed branching tree

Supply live outcomes and one constant at each child. A subtree
with positive fee already supplies the other constant. Otherwise
a single extra guard suffices.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace DeMorgan

open Diagram

variable {T U : BlockTree} {D E : Diagram} {a b : Bool}

theorem Diagram.Side.join_full (h : D.Side a) (k : E.Full) :
    (node a D E).Full := by
  apply (h.join (k.side a)).full
  obtain ⟨x,_⟩ := h.neutral
  obtain ⟨y,e⟩ := k.forced a
  exact ⟨(x,y),(absorb_iff (x := D.cut x) (y := E.cut y)).mpr (.inr e)⟩

theorem literal_full : (outer false).Full := by
  rintro (a|i)
  · exact ⟨a,by simp [outer]⟩
  contradiction

theorem literal_side (a : Bool) : (node (!a) (outer false) (inner false)).Side a := by
  constructor
  · intro j
    change Branch Empty Unit at j
    rcases j with i|u|⟨i,_⟩
    · contradiction
    · exact ⟨(a,()),(right_iff (x := (outer false).cut a) (y := (inner false).cut ()) u).mpr
        ⟨by simp [outer],by cases u; rfl⟩⟩
    contradiction
  exact ⟨(!a,()),(absorb_iff (x := (outer false).cut (!a))
    (y := (inner false).cut ())).mpr (.inl (by simp [outer]))⟩

def Offered (T : BlockTree) (a : Bool) :=
  ∃ D, Induces D T ∧ D.n = T.size + T.fee a ∧ D.Side a ∧ (0 < T.fee a → D.Full)

theorem BlockTree.offer (T : BlockTree) (b : Bool) : Offered T b := by
  induction T generalizing b with
  | leaf =>
    exact ⟨_,.right (!b) (.outer false) rfl (.inner false),rfl,literal_side b,by simp [fee]⟩
  | fork a T U ih ik =>
    obtain ⟨D,t,d,l,f⟩ := ih a
    obtain ⟨E,u,e,r,g⟩ := ik a
    have ind := Induces.branch a t u
    have plus : 0 < T.fee a + U.fee a → (node a D E).Full := by
      intro h
      by_cases p : 0 < T.fee a
      · exact (f p).join r
      exact l.join_full (g (by omega))
    by_cases same : a = b
    · subst b
      exact ⟨_,ind,by simp [node,d,e,size,fee]; omega,l.join r,by simpa [fee] using plus⟩
    rcases Nat.eq_zero_or_pos (T.fee a + U.fee a) with z|p
    · have h := literal_full.join (l.join r)
      exact ⟨_,.right a (.outer false) rfl ind,by simp [node,outer,size,fee,same,d,e]; omega,
        h.side _,fun _ => h⟩
    exact ⟨_,ind,by simp [node,d,e,size,fee,same]; omega,(plus p).side _,fun _ => plus p⟩

theorem BlockTree.attained (T : BlockTree) :
    ∃ D, Induces D T ∧ D.Full ∧ D.n = T.size + T.extra := by
  obtain ⟨D,t,d,s,h⟩ := T.offer false
  rw [T.extra_eq false]
  rcases Nat.eq_zero_or_pos (T.fee false) with z|p
  · exact ⟨_,.right false (.outer false) rfl t,literal_full.join s,by simp [node,outer,d,z]; omega⟩
  exact ⟨D,t,h p,by omega⟩

theorem BlockTree.optimum (T : BlockTree) :
    IsLeast {n | ∃ D, Induces D T ∧ D.count univ = 2^D.c + 1 ∧ D.n = n}
      (T.size + T.extra) := by
  obtain ⟨D,t,f,e⟩ := T.attained
  refine ⟨⟨D,t,(full_iff t.formula).mpr f,e⟩,?_⟩
  rintro _ ⟨E,u,g,rfl⟩
  exact u.lower ((full_iff u.formula).mp g)

end DeMorgan

end Mettapedia.Combinatorics.WitnessRigidity
