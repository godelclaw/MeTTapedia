import MettapediaFourColor.LocalPortDoublePatch
import MettapediaFourColor.LocalPortDoubleSeed
import MettapediaFourColor.LocalPortTieRestore

/-!
# Reading the three joins on one exterior

All vertices shared by an end tie remain distinct as vertices of
the exterior. The two retained ones are nonadjacent. The central
region only retains a single seam.
-/
namespace FourColor.Augment.Local.Port.Wheel.Fan.Tie
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Dual RimWord
open Fin.NatCast
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {V : Type} {G : SimpleGraph V} {x : V} {P Y : Index 2 → V}
namespace Double

local notation "H" => Moment.erase G (cut x P)
local notation "Z" => ring P Y
variable (b : Row G x P Y)
include b

omit b in
theorem retained (i : Fin 3) {v} (h : v ∈ patch x P Y i) (off : ¬cut x P v) :
    (i = 0 ∧ v = P 6) ∨ (i = 2 ∧ v = P 4) ∨ v = Y (pin i) := by
  rcases h with ⟨_,e⟩|rfl|rfl|e
  · exact False.elim (off (.inl e))
  · have l : ¬ (lo i).val < 4 := fun a => off (.inr ⟨lo i,a,rfl⟩)
    have z : i = 0 := (by decide +kernel : ∀ i, ¬ (lo i).val < 4 → i = 0) i l
    subst i
    exact .inl ⟨rfl,rfl⟩
  · have l : ¬ (hi i).val < 4 := fun a => off (.inr ⟨hi i,a,rfl⟩)
    have z : i = 2 := (by decide +kernel : ∀ i, ¬ (hi i).val < 4 → i = 2) i l
    subst i
    exact .inr (.inl ⟨rfl,rfl⟩)
  exact .inr (.inr e)

variable {p : V → Ink} (q : Region.Paints G (patch x P Y) p)
include q

theorem exterior : Vertex.Proper H p := by
  intro u v e
  apply q.diff e.2.2
  intro i au av
  have far0 : ¬G.Adj (P 6) (Y (pin 0)) := mt (b.link _ _).mp (by decide +kernel)
  have far2 : ¬G.Adj (P 4) (Y (pin 2)) := mt (b.link _ _).mp (by decide +kernel)
  rcases retained i au e.1 with ⟨a,rfl⟩|⟨a,rfl⟩|rfl <;>
    rcases retained i av e.2.1 with ⟨c,rfl⟩|⟨c,rfl⟩|rfl
  all_goals first
    | exact e.2.2.ne rfl
    | exact far0 (a ▸ e.2.2)
    | exact far2 (a ▸ e.2.2)
    | exact far0 (c ▸ e.2.2.symm)
    | exact far2 (c ▸ e.2.2.symm)
    | exact (by decide : (0 : Fin 3) ≠ 2) (a.symm.trans c)
    | exact (by decide : (2 : Fin 3) ≠ 0) (a.symm.trans c)

theorem read [Finite V] (disk : PlanarCuts H Z) : ∃ f, Vertex.Route H p f ∧ Pinned (f ∘ Z) := by
  have ok := exterior b q
  have hub (i : Index 2) (e : 4 ≤ i.val) : p (P i) ≠ p x := by
    apply q.diff (b.spoke _).symm
    intro j a h
    have d := apart b h (show x ∈ patch x P Y 1 from .inl ⟨rfl,rfl⟩)
    subst j
    rcases retained 1 a (b.spokeOff e) with ⟨m,_⟩|⟨m,_⟩|m
    · exact (by decide : (1 : Fin 3) ≠ 0) m
    · exact (by decide : (1 : Fin 3) ≠ 2) m
    exact b.away m.symm
  have lm : p (P 6) ≠ p (P 5) := (ok (disk.rim 6)).symm
  have rm : p (P 4) ≠ p (P 5) := ok (disk.rim 5)
  obtain ⟨zero,one,two,inj⟩ := labels _ _ _ (hub 6 (by decide)) (hub 5 (by decide)) lm
  let f := relabel (p x) (p (P 6)) (p (P 5))
  have fe {u v} (h : p u = p v) : f (p u) = f (p v) := congrArg f h
  have ne {u v} (h : p u ≠ p v) : f (p u) ≠ f (p v) := mt (inj _ _).mp h
  have l : p (Y 1) = p (P 6) := q.same 0 _ (.inr (.inr (.inr rfl))) _ (.inr (.inl rfl))
  have r : p (Y 3) = p (P 4) := q.same 2 _ (.inr (.inr (.inr rfl))) _ (.inr (.inr (.inl rfl)))
  have m : p (Y 2) = p x := q.same 1 _ (.inr (.inr (.inr rfl))) _ (.inl ⟨rfl,rfl⟩)
  refine ⟨f ∘ p,naming ok _ _ _,one,two,(fe m).trans zero,fe l,fe r,
    ne (ok (disk.rim 7)).symm,ne (ok (disk.rim 4)),?_,?_⟩
  · change f (p (P 4)) ≠ 0
    exact (ne (hub 4 (by decide))).trans_eq zero
  change f (p (P 4)) ≠ ink 2
  exact (ne rm).trans_eq two

end Double
end
end FourColor.Augment.Local.Port.Wheel.Fan.Tie
