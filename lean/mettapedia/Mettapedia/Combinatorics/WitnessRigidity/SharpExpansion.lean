import Mettapedia.Combinatorics.WitnessRigidity.ExpansionRank
import Mettapedia.Combinatorics.WitnessRigidity.SharpCover

/-!
# Sharp linear complexity of a restriction fiber

A product of s copies of t OR (u AND x) has 2s outside
variables. Its zero cell tests whether the two s-bit sets of
zero positions intersect. The complement factors into s copies
of a nonsingular two by two matrix, in any characteristic.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace DeMorgan

namespace Diagram

variable {D E : Diagram} {P : D.Out → Prop} {a : Bool} {i j k : ℕ}
  {X Y : Type} {f : X → X → D.Out} {g : Y → Y → E.Out}
variable {K : Type*} [Field K] [Fintype X] [Fintype Y]

universe v

structure Test (D : Diagram) (f : X → X → D.Out) : Prop where
  cross : D.Cross f
  independent : ∀ (K : Type v) [Field K], Independent K (fun x y => ¬D.cell (.inl false) (f x y))

theorem Test.join (x : Test.{v} D f) (y : Test.{v} E g) :
    Test.{v} (node false D E) (fun i j : X × Y => (f i.1 j.1,g i.2 j.2)) where
  cross := (x.cross.map Prod.fst Prod.fst).prod (y.cross.map Prod.snd Prod.snd) false
  independent := by
    intro K _
    convert (x.independent K).prod (y.independent K) using 1
    funext l r
    apply propext
    change (¬step false (D.cut (f l.1 r.1)) (E.cut (g l.2 r.2)) = .inl false) ↔ _
    rw [absorb_iff,not_or]
    rfl

def switchOne := node true (outer false) (node false (outer false) (inner false))

theorem switchOne_formula : Formula switchOne :=
  .node true (.outer false) (.node false (.outer false) (.inner false))

theorem switchOne_full : switchOne.Full :=
  by
    have e : (outer false).Full := (outer_shape false).full
    apply e.join (a := true)
    constructor
    · intro r
      change Branch Empty Unit at r
      rcases r with i|u|⟨i,_⟩
      · exact i.elim
      · exact ⟨(true,()),rfl⟩
      exact i.elim
    exact ⟨(false,()),rfl⟩

theorem switchOne_test : switchOne.Test (fun i j : Bool => (i,j,())) where
  cross := (Cross.left (.outer false) id).prod
    ((Cross.right (.outer false) id).prod (Cross.left (.inner false) fun _ => ()) false) true
  independent := by
    intro K _ c e i
    have l := e false
    have r := e true
    simp [cell,switchOne,node,step,gate,outer,inner,flag] at l r
    cases i
    · simpa [l] using r
    exact l

theorem hard_expansion (s : ℕ) (p : 0 < s) :
    ∃ (D : Diagram) (X : Type) (_ : Fintype X) (f : X → X → D.Out),
      Formula D ∧ D.Full ∧ D.c = s ∧ D.n = 2*s ∧ Fintype.card X = 2^s ∧ Test.{v} D f := by
  induction s, p using Nat.le_induction with
  | base =>
    exact ⟨_,Bool,inferInstance,_,switchOne_formula,switchOne_full,rfl,rfl,by simp,switchOne_test⟩
  | succ s _ ih =>
    obtain ⟨D,X,t,f,u,h,e,n,q,r⟩ := ih
    refine ⟨_,X × Bool,inferInstance,_,.node false u switchOne_formula,
      h.join ⟨switchOne_full.active,switchOne_full.forced _⟩,?_,?_,?_,r.join switchOne_test⟩
    · change D.c+1 = s+1; omega
    · change D.n+2 = 2*(s+1); omega
    rw [Fintype.card_prod,Fintype.card_bool,q,pow_succ]

theorem expansion_sharp (s : ℕ) (p : 0 < s) :
    ∃ D, Formula D ∧ D.c = s ∧ D.n = 2*s ∧ D.count univ = 2^s+1 ∧
      ∀ (K : Type v) [Field K] (m : ℕ),
      D.Expansion K (fun w => flag K (D.cell (.inl false) w)) m ↔ 2^s-1 ≤ m := by
  obtain ⟨D,X,t,f,u,g,i,j,e,z⟩ := hard_expansion.{v} s p
  refine ⟨D,u,i,j,by rw [← i]; exact (full_iff u).mpr g,?_⟩
  intro K _ m
  constructor
  · intro h
    rw [← e]
    exact z.cross.lower (z.independent K) h
  intro h
  exact ((g.surplus u K (.inl false)).linear).weaken
    (by rw [show D.n-D.c = s by omega]; exact h)

end Diagram

end DeMorgan

end Mettapedia.Combinatorics.WitnessRigidity
