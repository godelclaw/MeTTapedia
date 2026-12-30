import Mettapedia.Combinatorics.WitnessRigidity.SkipLoadSurplus
import Mettapedia.Combinatorics.WitnessRigidity.PortLineMenu

/-!
# Changing both ends of a matching edge by one common word
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PortLine
open Finset CrossRead SkipLaw SkipTrace SkipEdge SkipLoad RereadGap
open scoped Classical

noncomputable section

open scoped BigOperators

variable {I A : Type*} {G : I → I → Prop} {H : Finset (I × I)}
variable {i j : I} {x : Bits I}

/-- A column translates every vertex on a matching edge by the corresponding
word. Other vertices are fixed. -/
def shift (z : H → Bits A) (i : I) : Bits A :=
  if h : ∃ p : H, Incident p.val i then z h.choose else fun _ => false

theorem on_edge (h : Induced G H) (p : H) (hi : Incident p.val i) (z : H → Bits A) :
    shift z i = z p := by
  have he : ∃ p : H, Incident p.val i := ⟨p,hi⟩
  have hp : he.choose = p := Subtype.ext (h.disjoint he.choose.property p.property
    he.choose_spec hi)
  rw [shift,dite_eq_left he,hp]

def translate (z : H → Bits A) (y : I → Bits A) (i : I) (a : A) :=
  xor (y i a) (shift z i a)

theorem twice (z : H → Bits A) : Function.Involutive (translate z) := by
  intro y
  funext i a
  change xor (xor (y i a) (shift z i a)) (shift z i a) = y i a
  cases y i a <;> cases shift z i a <;> rfl

def column (H : Finset (I × I)) (z : H → Bits A) := (twice z).toPerm _

theorem change (y : I → Bits A) (z w : H → Bits A) (i : I) (a : A) :
    column H z y i a = column H w y i a ↔ shift z i a = shift w i a := by
  change xor (y i a) (shift z i a) = xor (y i a) (shift w i a) ↔ _
  cases y i a <;> cases shift z i a <;> cases shift w i a <;> decide

theorem columns (h : Induced G H) (y : I → Bits A) :
    Function.Injective (fun w => column H w y) := by
  intro z w he
  funext p a
  have hh := (change y z w p.val.1 a).mp (congrFun (congrFun he p.val.1) a)
  rwa [on_edge h p (Or.inl rfl),on_edge h p (Or.inl rfl)] at hh

theorem owner {y : I → Bits A} {z w : H → Bits A} {a : A}
    (hh : column H z y i a ≠ column H w y i a) :
    ∃ p : H, Incident p.val i := by
  by_contra hn
  exact hh ((change ..).mpr (by simp [shift,hn]))

theorem mate (hs : ∀ i j, G i j → G j i) (hl : ∀ i, ¬ G i i) (h : Induced G H)
    (p : H) (hi : Incident p.val i) :
    ∃ j, Incident p.val j ∧ G i j ∧ ∀ k, G i k → Incident p.val k → k = j := by
  have hg := h.arc _ p.property
  rcases hi with rfl|rfl
  · exact ⟨_,.inr rfl,hg,fun k hek hk => by
      rcases hk with rfl|rfl
      · exact (hl _ hek).elim
      rfl⟩
  exact ⟨_,.inl rfl,hs _ _ hg,fun k hek hk => by
    rcases hk with rfl|rfl
    · rfl
    exact (hl _ hek).elim⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.PortLine
