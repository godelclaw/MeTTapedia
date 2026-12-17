import Mettapedia.Combinatorics.WitnessRigidity.BlockExchange

/-!
# Composing formulas with shared or independent sources

A Boolean map preserving the outside median reads at most
one factor of a product. Consequently the source condition
can be checked separately at the two children of every gate.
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
variable {Z : Type*}

theorem Wire.sides (d : Formula D) (f : (node a D E).Out → Bool)
    (h : Wire (node a D E) f) :
    (∀ x y z, f (x,y) = f (x,z)) ∨ (∀ y x w, f (x,y) = f (w,y)) := by
  by_cases e : ∀ x y z, f (x,y) = f (x,z)
  · exact .inl e
  push Not at e
  obtain ⟨x,y,z,ne⟩ := e
  have one (w) (i j) (b : f (x,i) ≠ f (x,j)) : f (x,i) = f (w,i) := by
    have r : EqualPairs (node a D E) (x,i) (w,j) (w,i) (x,j) :=
      fun t => Prod.ext (d.symmetric _ _ t.1) rfl
    exact ((h.pairs r).resolve_right (fun k => b k.1)).1
  have same (u w) : f (x,u) = f (w,u) := by
    by_cases b : f (x,u) = f (x,y)
    · exact one w u z (b ▸ ne)
    exact one w u y b
  exact .inr (fun u v w => (same u v).symm.trans (same u w))

theorem Wired.join (l : Wired D p V) (r : Wired E q V)
    (d : Formula D) (e : Formula E) (a : Bool) :
    Wired (node a D E) (pairedOut a p q) V := by
  intro f h
  rcases Wire.sides d f h with g|g
  · have ne : Nonempty E.Out := Fintype.card_pos_iff.mp (by rw [env_card e]; exact Nat.pow_pos (by decide))
    obtain ⟨y⟩ := ne
    have v : Wire D (fun x => f (x,y)) := by
      intro i j k
      have u := h (i,y) (j,y) (k,y)
      simpa only [node,E.median_same] using u
    have eq : f ∘ pairedOut a p q = (fun x => f (x,y)) ∘ p := funext fun _ => g _ _ _
    rw [eq]
    exact l _ v
  have ne : Nonempty D.Out := Fintype.card_pos_iff.mp (by rw [env_card d]; exact Nat.pow_pos (by decide))
  obtain ⟨x⟩ := ne
  have v : Wire E (fun y => f (x,y)) := by
    intro i j k
    have u := h (x,i) (x,j) (x,k)
    simpa only [node,D.median_same] using u
  have eq : f ∘ pairedOut a p q = (fun y => f (x,y)) ∘ q := funext fun _ => g _ _ _
  rw [eq]
  exact r _ v

theorem wired_inner (s : Bool) (V : Finset (X → Bool)) :
    Wired (inner s) (fun _ => ()) V := fun _ _ => .inl (fun _ _ => rfl)

theorem wired_outer (s : Bool) {f : X → Bool} (m : f ∈ V) :
    Wired (outer s) f V :=
  fun g _ => .inr ⟨f,m,fun _ _ e => congrArg g e⟩

theorem Wired.reindex (h : Wired D p V) (r : Z → X)
    {Y : Finset (Z → Bool)} (inc : ∀ f ∈ V, f ∘ r ∈ Y) :
    Wired D (p ∘ r) Y := by
  intro f wire
  rcases h f wire with c|⟨g,m,k⟩
  · exact .inl (fun _ _ => c _ _)
  exact .inr ⟨_,inc g m,fun _ _ => k _ _⟩

end DeMorgan

end Mettapedia.Combinatorics.WitnessRigidity
