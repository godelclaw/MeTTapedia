import MettapediaFourColor.LocalPortHaloQuotient

/-!
# Simultaneously lifting disks with common boundary vertices

Choose all new vertex values together. The only overlap allowed
between two disks is on the rim, where both readings are the old
value. All vertices outside the interiors are fixed.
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

variable (d : Pack G rot t) {p : V → Ink}

def repair (rot : ∀ j, Equiv.Perm (L j)) (t : ∀ j, Place (L j) → V)
    (p : V → Ink) (j : J) : Place (L j) → Ink :=
  spread (rot j) (fun i => p (t j (u i))) (p (t j pole))

include d

theorem Pack.agree (p : V → Ink) (v : V) :
    ∃ z, (∀ j a, t j a = v → z = repair rot t p j a) ∧
      ((∀ j, v ∉ part t j) → z = p v) := by
  by_cases hit : ∃ j, v ∈ part t j
  · obtain ⟨j,a,h,rfl⟩ := hit
    refine ⟨repair rot t p j a,?_,fun off => (off j ⟨a,h,rfl⟩).elim⟩
    intro k b e
    obtain rfl := d.separate h e.symm
    rw [d.embed _ e]
  push Not at hit
  refine ⟨p v,?_,fun _ => rfl⟩
  intro j a e
  have off : ¬ inner a := fun h => hit j ⟨_,h,e⟩
  rw [← e]
  cases a with
  | u _ => rfl
  | _ => exact (off trivial).elim

theorem Pack.lift (ok : Region.Paints G (part t) p) :
    ∃ z, Vertex.Proper G z ∧ (∀ j a, z (t j a) = repair rot t p j a) ∧
      ∀ v, (∀ j, v ∉ part t j) → z v = p v := by
  choose z h keep using d.agree p
  have read (j a) := h (t j a) j a rfl
  have within {i l} (e : G.Adj i l) (hj : ∃ j, i ∈ part t j) : z i ≠ z l := by
    obtain ⟨j,a,m,rfl⟩ := hj
    obtain ⟨b,rfl,step⟩ := d.openEdge j m e
    rw [read,read]
    exact step.elim (fun f => (d.star ok j).fill f) (fun f => ((d.star ok j).fill f).symm)
  refine ⟨z,?_,read,keep⟩
  intro i l e
  by_cases first : ∃ j, i ∈ part t j
  · exact within e first
  by_cases last : ∃ j, l ∈ part t j
  · exact (within e.symm last).symm
  push Not at first last
  rw [keep i first,keep l last]
  exact ok.diff e (fun j a => (first j a).elim)

open SimpleGraphDartRotation

theorem Pack.reduce [Finite V] [G.LocallyFinite] [Nonempty J] {R : Data G}
    (geo : WheelGeometricDomain.Data R) (con : G.Connected)
    (small : Region.Supply G) : Islands.Sides.paintable G := by
  obtain ⟨j⟩ := ‹Nonempty J›
  obtain ⟨i⟩ := d.starts j
  obtain ⟨p,h⟩ := Region.family (d.regions con) geo con
    ⟨(t j pole,t j (c i)),d.disk j (.pc i)⟩ (i := j)
    ⟨pole,trivial,rfl⟩ ⟨c i,trivial,rfl⟩ small
  obtain ⟨z,w,_⟩ := d.lift h
  exact ⟨z,w⟩
end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Halo
