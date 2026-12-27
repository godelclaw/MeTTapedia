import MettapediaFourColor.LocalPortLevelingSign

/-!
# The even tags are actual two-colour components
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Leveling
open Zigzag Rails

variable {V I : Type} {G : SimpleGraph V} {C : Frame G I}
  {f : Sym2 V → Ink} {a b : Colour} {w : Rails.Word I}

/-- The chosen vertex is only an address. Each change will travel along
a path in the component to that same vertex. -/
def root (H : SimpleGraph V) (x : V) := (H.connectedComponentMk x).out

theorem reach (H : SimpleGraph V) (x : V) : H.Reachable x (root H x) :=
  ConnectedComponent.exact (H.connectedComponentMk x).out_eq.symm

def names (C : Frame G I) (f : Sym2 V → Ink) (a b : Colour) (i : Rails.Port I) :=
  root (band C f a b) (C.src i)

def InPair (a b : Colour) (w : Rails.Word I) (i : Rails.Port I) :=
  w i = a ∨ w i = b

variable [Finite I] [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

theorem even (g : Geometry G) (h : Proper G C.side f) (r : Shows C f w)
    (n : a ≠ b) {l : List (Rails.Port I)} (p : l.Nodup)
    (all : ∀ i, i ∈ l ↔ InPair a b w i) : EvenTags l (names C f a b) := by
  classical
  let := Fintype.ofFinite I
  intro z
  let H := band C f a b
  let A (x) := C.side x ∧ root H x = z
  have count (c) (e : c = a ∨ c = b) :
      ((visits C w A c).card : F2) =
        (@Finset.filter V A (fun _ => Classical.propDecidable _) Finset.univ).card := by
    apply parity g h r A (fun _ u => u.1)
    intro x y u v xy t
    have d : H.Adj x y := ⟨xy,u.1,v,by rw [t]; exact e.imp (congrArg shade) (congrArg shade)⟩
    exact ⟨v,(congrArg (fun t : H.ConnectedComponent => t.out)
      (ConnectedComponent.sound d.symm.reachable)).trans u.2⟩
  let B := visits C w A a
  let D := visits C w A b
  have visit (Q : V → Prop) (i : Rails.Port I) (c) (u : i ∈ visits C w Q c) :
      w i = c := (Finset.mem_filter.mp u).2.2
  have dis : Disjoint B D := by
    apply Finset.disjoint_left.mpr
    intro i u v
    exact n ((visit _ _ _ u).symm.trans (visit _ _ _ v))
  have both : l.toFinset.filter (fun i => names C f a b i = z) = B ∪ D := by
    ext i
    simp [B,D,visits,all,InPair,A,C.near,names,H]
    tauto
  have t := congrArg (fun S : Finset (Rails.Port I) => (S.card : F2)) both
  simp only [Finset.card_union_of_disjoint dis,B,D,Nat.cast_add,
    count a (.inl rfl),count b (.inr rfl)] at t
  rw [Finset.card_filter,List.sum_toFinset _ p] at t
  simp only [Nat.cast_list_sum,List.map_map,Function.comp_def,apply_ite Nat.cast,
    Nat.cast_one,Nat.cast_zero] at t
  unfold tally
  rw [t]
  exact (by decide +kernel : ∀ x : F2, x+x = 0) _

end Leveling

end
end FourColor.Augment.Local.Port.Height
