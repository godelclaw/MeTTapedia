import Mettapedia.Combinatorics.WitnessRigidity.BlockSources

/-!
# A pair with three independent sources or two shared ones

Both choices keep the two block literals under AND.
The shared version reads each of two outside bits twice.
It supplies every outcome except the constant one.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace DeMorgan

open Diagram

variable {T U : BlockTree} {D E : Diagram} {a b : Bool}
variable {X : Type*} {p : X → D.Out} {q : X → E.Out}
  {W U' : Set X} {A B C : Set (X → Bool)}
  {i : D.Live} {j : E.Live}
variable {V Y : Finset (X → Bool)} {m n : ℕ}
variable {m' n' : ℕ} {s : Bool}

def switchBit (b : Bool) := node b (outer false) (inner false)
def switched (b : Bool) (x : Bool) : (switchBit b).Out := (x,())

theorem switch_tree (b : Bool) : Induces (switchBit b) .leaf :=
  .right b (.outer _) rfl (.inner _)

theorem switch_wired {f : X → Bool} (k : f ∈ V) (b : Bool) :
    Wired (switchBit b) (switched b ∘ f) V :=
  (wired_outer false k).join (wired_inner false _) (.outer _) (.inner _) b

theorem single_source : Available .leaf 1 1 false := by
  classical
  refine ⟨Bool,_,switched false,{id},switch_tree _,
    switch_wired (f := id) (mem_singleton_self _) _,le_rfl,by simp,?_⟩
  rintro (b|i) h
  · cases b
    · exact ⟨false,rfl⟩
    simp at h
  change Branch Empty Unit at i
  rcases i with a|u|⟨a,_⟩
  · contradiction
  · exact ⟨true,rfl⟩
  contradiction

def doubleBit := node false (switchBit true) (switchBit true)

def doubleInput (x y : Bool) : doubleBit.Out := (switched true x,switched true y)

theorem double_tree : Induces doubleBit (.fork false .leaf .leaf) :=
  .branch _ (switch_tree _) (switch_tree _)

theorem double_wired {f g : X → Bool} (l : f ∈ V) (r : g ∈ V) :
    Wired doubleBit (fun x => doubleInput (f x) (g x)) V :=
  (switch_wired l true).join (switch_wired r true)
    (switch_tree _).formula (switch_tree _).formula false

abbrev PairCode := Branch (Branch Empty Unit) (Branch Empty Unit)

def tripleBit := node false doubleBit (outer false)
def tripleInput (x : Bool × Bool × Bool) : tripleBit.Out := (doubleInput x.1 x.2.1,x.2.2)

def tripleCut (x : Bool × Bool × Bool) : Code (Branch PairCode Empty) := tripleBit.cut (tripleInput x)

private theorem triple_surj :
    ∀ z : Code (Branch PairCode Empty), (z = .inl true → true = true) →
    ∃ x, tripleCut x = z := by
  rintro (b|i|j|⟨i,j⟩) _
  · cases b
    · exact ⟨(false,false,false),rfl⟩
    exact ⟨(true,true,true),rfl⟩
  · change PairCode at i
    rcases i with t|u|⟨t,u⟩
    · rcases t with j|z|⟨j,_⟩ <;> first | contradiction | exact ⟨(false,true,true),rfl⟩
    · rcases u with j|z|⟨j,_⟩ <;> first | contradiction | exact ⟨(true,false,true),rfl⟩
    rcases t with j|z|⟨j,_⟩ <;> try contradiction
    rcases u with j|z|⟨j,_⟩ <;> first | contradiction | exact ⟨(false,false,true),rfl⟩
  · contradiction
  contradiction

theorem three_sources : Available (.fork false .leaf .leaf) 3 3 true := by
  classical
  let f (x : Bool × Bool × Bool) := x.1
  let g (x : Bool × Bool × Bool) := x.2.1
  let h (x : Bool × Bool × Bool) := x.2.2
  let V : Finset (Bool × Bool × Bool → Bool) := {f,g,h}
  have size : V.card ≤ 3 := by
    exact (card_insert_le _ _).trans (Nat.succ_le_succ
      ((card_insert_le _ _).trans (Nat.succ_le_succ (by simp))))
  refine ⟨_,_,tripleInput,V,.left false double_tree (.outer false) rfl,?_,le_rfl,size,?_⟩
  · exact (double_wired (f := f) (g := g) (V := V) (by simp [V]) (by simp [V])).join
      (wired_outer false (f := h) (by simp [V])) double_tree.formula (.outer false) false
  exact triple_surj

def pairOnly := node true (outer true) (outer true)
def reused := node false doubleBit pairOnly

def reusedInput (x : Bool × Bool) : reused.Out := (doubleInput x.1 x.2,x.1,x.2)

def reusedCut (x : Bool × Bool) : Code (Branch PairCode (Branch Empty Empty)) :=
  reused.cut (reusedInput x)

private theorem reuse_surj :
    ∀ z : Code (Branch PairCode (Branch Empty Empty)), (z = .inl true → false = true) →
    ∃ x, reusedCut x = z := by
  rintro (b|i|j|⟨i,j⟩) h
  · cases b
    · exact ⟨(true,true),rfl⟩
    simp at h
  · change PairCode at i
    rcases i with t|u|⟨t,u⟩
    · rcases t with j|z|⟨j,_⟩ <;> first | contradiction | exact ⟨(false,true),rfl⟩
    · rcases u with j|z|⟨j,_⟩ <;> first | contradiction | exact ⟨(true,false),rfl⟩
    rcases t with j|z|⟨j,_⟩ <;> try contradiction
    rcases u with j|z|⟨j,_⟩ <;> first | contradiction | exact ⟨(false,false),rfl⟩
  · rcases j with u|u|⟨u,_⟩ <;> contradiction
  rcases j with u|u|⟨u,_⟩ <;> contradiction

theorem two_sources : Available (.fork false .leaf .leaf) 4 2 false := by
  classical
  let V : Finset (Bool × Bool → Bool) := {Prod.fst,Prod.snd}
  have size : V.card ≤ 2 := (card_insert_le _ _).trans (Nat.succ_le_succ (by simp))
  have side : Formula pairOnly := .node true (.outer _) (.outer _)
  refine ⟨_,_,reusedInput,V,.left false double_tree side rfl,?_,le_rfl,size,?_⟩
  · have x : (Prod.fst : Bool × Bool → Bool) ∈ V := by simp [V]
    have y : (Prod.snd : Bool × Bool → Bool) ∈ V := by simp [V]
    exact (double_wired x y).join
      ((wired_outer true x).join (wired_outer true y) (.outer _) (.outer _) true)
      double_tree.formula side false
  exact reuse_surj

end DeMorgan

end Mettapedia.Combinatorics.WitnessRigidity
