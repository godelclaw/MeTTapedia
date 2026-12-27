import Mettapedia.Combinatorics.WitnessRigidity.PrivateCutWidth

/-!
# Escaping a small family at a column of another tile
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrivateCut
open Finset Mettapedia.Combinatorics.WitnessRigidity.Comparison Mettapedia.Combinatorics.WitnessRigidity.ProofPullback
open scoped Classical

variable {X Y : Type*} {m n : ℕ} {F : Source X Y m} {D : ℕ → Test X Y}

noncomputable section

variable {A : Fin m → X → Prop} {B : Fin m → Y → Prop}

theorem cell (t : tiled F A B) {i : Fin m} {x : X} {y : Y}
    (a : A i x) (b : B i y) : exclusive F i x y := by
  have v := (t.1 _ _ _).mpr ⟨a,b⟩
  obtain ⟨_,_,u⟩ := t.2 x y
  exact ⟨v,fun j g => (u j g).trans (u _ v).symm⟩

def escape (A : Fin m → X → Prop) (B : Fin m → Y → Prop)
    (F : Source X Y m) (w : ℕ) :=
  ∀ (s : Finset ℕ), #s ≤ w → ∀ i j : Fin m, i ≠ j → i.val ∈ s → j.val ∈ s →
    ∃ x v, A i x ∧ B j v ∧ ∀ l : Fin m, l.val ∈ s → F l x v

theorem escape.resists {w : ℕ} (a : escape A B F w) (t : tiled F A B)
    (e : essential F) : resist F w := by
  intro s small G g inside i j p q
  by_contra n
  have present (l : Fin m) (f : ∀ x y, exclusive F l x y → ¬G x y) : l.val ∈ s := by
    obtain ⟨x,y,h⟩ := e l
    obtain ⟨k,b,v⟩ := inside x y (f x y h)
    exact h.2 k v ▸ b
  have hi := present i p
  have hj := present j q
  obtain ⟨x,v,ix,jv,xv⟩ := a s small i j n hi hj
  obtain ⟨z,u,jz,iu,zu⟩ := a s small j i (Ne.symm n) hj hi
  have yes (l : X) (r : Y) (free : ∀ k : Fin m, k.val ∈ s → F k l r) : G l r := by
    by_contra no
    obtain ⟨k,b,f⟩ := inside l r no
    exact f (free k b)
  exact (g.nested x z v u (yes _ _ xv) (yes _ _ zu)).elim
    (p x u (cell t ix iu)) (q z v (cell t jz jv))

end

end Mettapedia.Combinatorics.WitnessRigidity.PrivateCut
