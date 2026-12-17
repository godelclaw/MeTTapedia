import Mettapedia.Combinatorics.WitnessRigidity.BinaryProbes

/-!
# What the block sees of the outside assignment

Treat the output of each maximal block-free subtree as
one binary observation. The input type X permits arbitrary
sharing and restrictions. Probes record changes in those
observations on the selected representatives.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace DeMorgan

open Diagram

variable {T U : BlockTree} {D E : Diagram} {a b : Bool}
variable {X : Type*} {p : X → D.Out} {q : X → E.Out}
  {W U' : Set X} {A B C : Set (X → Bool)}
  {i : D.Live} {j : E.Live}

def BlockTree.base : BlockTree → ℕ
  | .leaf => 0
  | .fork a t u => t.size + t.fee a + (u.size + u.fee a)

theorem BlockTree.gap (T : BlockTree) (a : Bool) : T.size + T.fee a ≤ T.base + 1 := by
  cases T with
  | leaf => simp [base,size,fee]
  | fork b t u =>
    simp only [base,size,fee]
    split <;> omega

theorem BlockTree.total (T : BlockTree) :
    T.size + T.extra = max T.base (T.size + 1) := by
  cases T <;> simp only [base,size,extra] <;> omega

def Shows (D : Diagram) (p : X → D.Out) (W : Set X) (r : Code D.Live) :=
  ∃ x ∈ W, D.cut (p x) = r

def RealizesLive (D : Diagram) (p : X → D.Out) (W : Set X) :=
  ∀ i, Shows D p W (.inr i)

def Supplies (D : Diagram) (p : X → D.Out) (W : Set X) (b : Bool) :=
  Shows D p W (.inl b)

def Fiber (D : Diagram) (p : X → D.Out) (W : Set X) (i : D.Live) :=
  {x | x ∈ W ∧ D.cut (p x) = .inr i}

structure Controls (D : Diagram) (T : BlockTree) (p : X → D.Out) (A : Set (X → Bool)) :
    Prop where
  tree : Induces D T
  read : ∀ x y, Agree A x y → D.cut (p x) = D.cut (p y)
  anchor : ∃ i, ∀ x y, D.cut (p x) = .inr i → D.cut (p y) = .inr i → Agree A x y
  prices : ∀ {W}, RealizesLive D p W → Probes A W T.base ∧
    ∀ a, Supplies D p W (!a) → Probes A W (T.size + T.fee a)

theorem Controls.information (h : Controls D T p A) (live : RealizesLive D p W)
    (l : Supplies D p W a) (r : Supplies D p W (!a)) :
    Probes A W (T.size + 1) := by
  have full : ∀ z, Shows D p W z := by
    rintro (b|i)
    · rcases bool_split a b with rfl|rfl
      · exact l
      exact r
    exact live i
  apply many_probes (fun x => D.cut (p x)) h.read univ (fun z _ => full z)
  rw [card_univ,h.tree.formula.code_card,h.tree.size]
  omega

theorem Controls.full (h : Controls D T p A) (all : ∀ z, Shows D p W z) :
    Probes A W (T.size + T.extra) := by
  rw [T.total]
  have live : RealizesLive D p W := fun i => all _
  rcases le_total T.base (T.size+1) with l|l
  · rw [max_eq_right l]
    exact h.information (a := true) live (all _) (all _)
  rw [max_eq_left l]
  exact (h.prices live).1

theorem controls_single (s : Bool) (p : X → (inner s).Out) :
    Controls (inner s) .leaf p ∅ := by
  refine ⟨.inner _,fun _ _ _ => rfl,⟨(),by simp [Agree]⟩,?_⟩
  intro W _
  refine ⟨.start _ _,fun b z => ?_⟩
  obtain ⟨x,_,e⟩ := z
  simp [inner] at e

end DeMorgan

end Mettapedia.Combinatorics.WitnessRigidity
