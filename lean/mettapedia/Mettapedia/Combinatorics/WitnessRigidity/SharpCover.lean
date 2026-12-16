import Mettapedia.Combinatorics.WitnessRigidity.RectangularTests

/-!
# Optimal number of subcubes in an overlapping cover

A live cell can test one OR on each of several independent pairs.
Each minimal input requires a different subcube. The global
restriction family is still full.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace DeMorgan

namespace Diagram

variable {D E : Diagram} {P : D.Out → Prop} {a : Bool} {i j k : ℕ}
  {X Y : Type} {f : X → X → D.Out} {g : Y → Y → E.Out}

theorem Fooling.join {r : Code D.Live} {s : Code E.Live}
    (p : D.Fooling (D.cell r) f) (q : E.Fooling (E.cell s) g)
    {t : Code (node a D E).Live}
    (e : ∀ (u : Code D.Live) (v : Code E.Live), step a u v = t ↔ u = r ∧ v = s) :
    (node a D E).Fooling ((node a D E).cell t)
      (fun x y : X × Y => (f x.1 y.1,g x.2 y.2)) where
  cross := (p.cross.map Prod.fst Prod.fst).prod (q.cross.map Prod.snd Prod.snd) a
  diagonal i := (e _ _).mpr ⟨p.diagonal _,q.diagonal _⟩
  distinguish i j h l := by
    obtain ⟨b,c⟩ := (e (D.cut (f i.1 j.1)) (E.cut (g i.2 j.2))).mp h
    obtain ⟨u,v⟩ := (e (D.cut (f j.1 i.1)) (E.cut (g j.2 i.2))).mp l
    exact Prod.ext (p.distinguish _ _ b u) (q.distinguish _ _ c v)

def pairGuard := node false (node true (outer false) (outer true)) (inner false)

def lastLive : pairGuard.Live := .inr (.inl ())

theorem pairGuard_formula : Formula pairGuard :=
  .node false (.node true (.outer false) (.outer true)) (.inner false)

theorem pairGuard_side : pairGuard.Side true := by
  constructor
  · intro j
    change Branch (Branch Empty Empty) Unit at j
    rcases j with (i|u|⟨i,_⟩)|k|⟨(i|u|⟨i,_⟩),_⟩ <;> first | contradiction | exact ⟨((true,true),()),rfl⟩
  exact ⟨((false,true),()),rfl⟩

theorem pairGuard_test :
    pairGuard.Fooling (pairGuard.cell (.inr lastLive)) (fun i j : Bool => ((i,j),())) where
  cross := ((Cross.left (.outer false) id).prod (Cross.right (.outer true) id) true).prod
    (Cross.left (.inner false) fun _ => ()) false
  diagonal i := by cases i <;> rfl
  distinguish i j := by
    cases i <;> cases j <;> simp [cell,pairGuard,node,outer,inner,step,gate]

theorem hard_cover (k : ℕ) :
    ∃ (D : Diagram) (r : Code D.Live) (X : Type) (_ : Fintype X) (f : X → X → D.Out),
      Formula D ∧ D.Full ∧ D.c = k ∧ D.n = 2*k+1 ∧ Fintype.card X = 2^k ∧
        r ≠ .inl true ∧ D.Fooling (D.cell r) f := by
  induction k with
  | zero =>
    have h : (outer false).Full := (outer_shape false).full
    refine ⟨_,.inl false,Unit,inferInstance,fun _ _ => false,.outer false,h,
      rfl,rfl,by simp,by simp,?_⟩
    exact ⟨Cross.left (.outer false) (fun _ => false),fun _ => rfl,fun _ _ _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨D,r,X,t,f,u,g,i,j,m,v,z⟩ := ih
    refine ⟨_,step true r (.inr lastLive),X × Bool,inferInstance,
      fun x y => (f x.1 y.1,((x.2,y.2),())),.node true u pairGuard_formula,
      g.join pairGuard_side,?_,?_,?_,?_,?_⟩
    · change D.c+1 = k+1; omega
    · change D.n+2 = 2*(k+1)+1; omega
    · rw [Fintype.card_prod,Fintype.card_bool,m,pow_succ]
    · intro h
      exact ((absorb_iff (a := true) (x := r) (y := Sum.inr lastLive)).mp h).elim v (by simp)
    apply z.join pairGuard_test
    intro x y
    rcases r with (_|_)|l
    · exact right_iff lastLive
    · contradiction
    exact pair_iff l lastLive

theorem cover_sharp (k : ℕ) :
    ∃ D, Formula D ∧ D.c = k ∧ D.n = 2*k+1 ∧ D.count univ = 2^k+1 ∧
      ∃ r, ∀ m, D.Cover (D.cell r) m ↔ 2^k ≤ m := by
  obtain ⟨D,r,X,t,f,u,g,i,j,e,_,z⟩ := hard_cover k
  refine ⟨D,u,i,j,by rw [← i]; exact (full_iff u).mpr g,r,fun m => ?_⟩
  constructor
  · intro h
    have := z.lower h
    omega
  intro h
  exact ((g.surplus u ℤ r).cover).weaken (by rw [show D.n-D.c-1 = k by omega]; exact h)

end Diagram

end DeMorgan

end Mettapedia.Combinatorics.WitnessRigidity
