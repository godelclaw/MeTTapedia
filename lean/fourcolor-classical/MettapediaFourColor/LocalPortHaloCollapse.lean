import MettapediaFourColor.LocalPortHaloDeficit

/-!
# Forgetting and restoring entire disk interiors

Map every interior to its own vertex. The new graph is read
directly from the original edges. One colouring of it supplies
all poles and rims at once, independently of minimality.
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

abbrev Group (t : ∀ j, Place (L j) → V) := Set.range (Region.group (part t))

def collapse (t : ∀ j, Place (L j) → V) : V → Group t :=
  Set.rangeFactorization (Region.group (part t))

variable [Finite V] (d : Pack G rot t) (con : G.Connected)
include d con

theorem Pack.coincide (j : J) {a b : V} (u : a ∈ part t j) (v : b ∈ part t j) :
    collapse t a = collapse t b :=
  Subtype.ext ((Region.class_of (d.regions con) u).trans (Region.class_of (d.regions con) v).symm)

theorem Pack.shrink [Nonempty J] : Nat.card (Group t) < Nat.card V := by
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite (Group t)
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  apply Fintype.card_lt_of_surjective_not_injective (collapse t) Set.rangeFactorization_surjective
  obtain ⟨j⟩ := ‹Nonempty J›
  obtain ⟨i⟩ := d.starts j
  intro inj
  exact (d.disk j (.pc i)).ne (inj (d.coincide con j ⟨pole,trivial,rfl⟩ ⟨c i,trivial,rfl⟩))

theorem Pack.project {p : Group t → Ink} (ok : Vertex.Proper (G.map (collapse t)) p) :
    Region.Paints G (part t) (p ∘ collapse t) := by
  refine ⟨fun j _ x _ y => congrArg p (d.coincide con j x y),?_⟩
  intro a b e off
  apply ok
  apply map_adj_apply' e
  intro eq
  have name : Region.group (part t) a = Region.group (part t) b := congrArg Subtype.val eq
  obtain ⟨j,h,l⟩ := ((Region.equivalent (d.regions con) _ _).mp name).resolve_left e.ne
  exact off j l h

theorem Pack.descend (smaller : Islands.Sides.paintable (G.map (collapse t))) :
    Islands.Sides.paintable G := by
  obtain ⟨_,ok⟩ := smaller
  obtain ⟨p,h,_⟩ := d.lift (d.project con ok)
  exact ⟨p,h⟩
end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Halo
