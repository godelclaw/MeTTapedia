import MettapediaFourColor.LocalPortHaloLift
import MettapediaFourColor.ConnectedRegionBoundary

/-!
# Recognizing disk occurrences in an arbitrary host

The interiors are disjoint and have no extra contacts. Rims may
overlap and can have additional edges. The lengths can differ.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Halo
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Ring
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open LowFaces EndPiece
open Place
variable {J V : Type} {L : J → Type} {G : SimpleGraph V}
  {rot : ∀ j, Equiv.Perm (L j)} {t : ∀ j, Place (L j) → V}
  {j k : J} {a b : Place (L j)} {v : V}

def inner {I : Type} : Place I → Prop
  | .u _ => False
  | _ => True

def part (t : ∀ j, Place (L j) → V) (j : J) : Set V :=
  {v | ∃ a, inner a ∧ t j a = v}

structure Pack (G : SimpleGraph V) (rot : ∀ j, Equiv.Perm (L j))
    (t : ∀ j, Place (L j) → V) : Prop where
  disk : ∀ j, ∀ ⦃a b⦄, Step (rot j) a b → G.Adj (t j a) (t j b)
  openEdge : ∀ j, ∀ ⦃a v⦄, inner a → G.Adj (t j a) v →
    ∃ b, t j b = v ∧ (Step (rot j) a b ∨ Step (rot j) b a)
  embed : ∀ j, Function.Injective (t j)
  separate : ∀ ⦃j k a b⦄, inner a → t j a = t k b → j = k
  ring : ∀ j, ∀ i l, (rot j).SameCycle i l
  starts : ∀ j, Nonempty (L j)

variable (d : Pack G rot t)
include d

theorem Pack.disjoint (h : v ∈ part t j) (g : v ∈ part t k) : j = k := by
  obtain ⟨_,u,f⟩ := h
  obtain ⟨_,_,e⟩ := g
  exact d.separate u (f.trans e.symm)

theorem Pack.boundary (j k : J) (i : L j) : t j (u i) ∉ part t k := by
  rintro ⟨a,h,e⟩
  obtain rfl := d.separate h e
  have eq := d.embed _ e
  subst a
  exact h

theorem Pack.connected (j : J) : (G.induce (part t j)).Connected := by
  let z : part t j := ⟨t j pole,pole,trivial,rfl⟩
  let node (a : Place (L j)) (ha : inner a) : part t j := ⟨t j a,a,ha,rfl⟩
  have C (i : L j) : (G.induce (part t j)).Reachable z (node (c i) trivial) :=
    Adj.reachable (d.disk j (.pc i))
  have Q (i : L j) : (G.induce (part t j)).Reachable z (node (q i) trivial) :=
    (C i).trans (Adj.reachable (d.disk j (.qc i)).symm)
  have path (v : part t j) : (G.induce (part t j)).Reachable z v := by
    obtain ⟨v,a,m,rfl⟩ := v
    cases a with
    | u _ => exact m.elim
    | pole => exact .refl _
    | c i => exact C i
    | q i => exact Q i
    | r i => exact (C i).trans (Adj.reachable (d.disk j (.rc i)).symm)
    | x i => exact (Q i).trans (Adj.reachable (d.disk j (.xq i)).symm)
    | y i => exact (Q i).trans (Adj.reachable (d.disk j (.yq i)).symm)
  let _ : Nonempty (part t j) := ⟨z⟩
  exact ⟨fun x y => (path x).symm.trans (path y)⟩
end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Halo
