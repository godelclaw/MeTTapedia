import MettapediaFourColor.LocalPortHaloPack

/-!
# Connected complements and the colours supplied by a quotient

The boundary cycle joins every possible entrance. The reduced
colouring has a single value at the interior of each disk. This
value is excluded from all its rim positions.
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

variable (d : Pack G rot t)
include d

theorem Pack.exterior [Finite V] (con : G.Connected) (j : J) :
    (G.induce (part t j)ᶜ).Connected := by
  let _ : Finite (L j) := Finite.of_injective (fun i => t j (u i))
    (fun _ _ h => Place.u.inj (d.embed j h))
  let rim (i : L j) : ↥((part t j)ᶜ) := ⟨t j (u i),d.boundary j j i⟩
  obtain ⟨root⟩ := d.starts j
  have reaches (i : L j) : (G.induce (part t j)ᶜ).Reachable (rim root) (rim i) := by
    obtain ⟨n,rfl⟩ := (d.ring j root i).exists_nat_pow_eq
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',Equiv.Perm.mul_apply]
      exact ih.trans (Adj.reachable (d.disk j (.uu _)))
  apply ConnectedRegionBoundary.connected G _ (rim root) con
  intro w off h e
  have inD : w ∈ part t j := not_not.mp off
  obtain ⟨a,m,rfl⟩ := inD
  obtain ⟨b,eq,_⟩ := d.openEdge j m e
  have boundary : ¬ inner b := fun u => h.property ⟨b,u,eq⟩
  cases b with
  | u i =>
    have same : rim i = h := Subtype.ext eq
    rw [← same]
    exact (reaches i).symm
  | _ => exact (boundary trivial).elim

theorem Pack.regions [Finite V] (con : G.Connected) : Region.Regions G (part t) :=
  ⟨fun _ _ _ a b => d.disjoint a b,d.connected,d.exterior con⟩

theorem Pack.star {p : V → Ink} (h : Region.Paints G (part t) p) (j : J) :
    Star (rot j) (fun i => p (t j (u i))) (p (t j pole)) := by
  refine ⟨fun i => h.diff (d.disk j (.uu i)) (fun k a => (d.boundary j k i a).elim),?_⟩
  intro i
  have eq := h.same j _ (show t j (x i) ∈ part t j from ⟨x i,trivial,rfl⟩)
    _ (show t j pole ∈ part t j from ⟨pole,trivial,rfl⟩)
  rw [← eq]
  exact h.diff (d.disk j (.ux i)) (fun k a => (d.boundary j k i a).elim)
end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Halo
