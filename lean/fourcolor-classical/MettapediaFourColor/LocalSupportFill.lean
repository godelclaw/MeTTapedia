import MettapediaFourColor.LocalSupportPartner

/-!
# The only obstruction left by the two perfect matchings
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Support
open SimpleGraph Finset Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24InducedHexCorridorTypes GoertzelV24TwoEdgeCutMinimality
open GoertzelV24BridgelessFaceTwoSided
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

attribute [local instance] Classical.propDecidable
open Region.Cut
variable {V : Type} {G F H M : SimpleGraph V} {S : V → Prop} {i j : V}

variable {z : Sym2 V → Ink}

/-- A linear filling is fixed and nonzero on the gaps and has no zero
at a common edge. Zeros on alternating circuits are allowed. -/
structure Trial (G F H : SimpleGraph V) (z : Sym2 V → Ink) : Prop where
  closed : Boundary G z 0
  gap : ∀ ⦃i j⦄, (G \ (F ⊔ H)).Adj i j → z s(i, j) ≠ 0
  marked : ∀ ⦃i j⦄, F.Adj i j → H.Adj i j → z s(i, j) ≠ 0

def Saturated (F H : SimpleGraph V) (z : Sym2 V → Ink) (i : V) :=
  ¬mark F H i ∧ ∀ c : Ink, ∃ j k, (F ⊔ H).Reachable i j ∧
    (F ⊔ H).Adj j k ∧ z s(j, k) = c

theorem Trial.safe (m : Local.Full G F) (n : Local.Full G H)
    (w : Trial G F H z) :
    Safe (F ⊔ H) z ↔ ¬∃ i, Saturated F H z i := by
  constructor
  · rintro ok ⟨i,_,full⟩
    obtain ⟨c,p⟩ := ok i
    obtain ⟨j,k,r,e,h⟩ := full c
    exact (p _ r).2 _ e h.symm
  intro no i
  by_cases b : mark F H i
  · refine ⟨0,fun j r => ⟨fun _ => rfl,?_⟩⟩
    intro k e
    obtain ⟨v,f,h⟩ := same_mark m n r b
    have d : k = v := e.elim (fun t => m.unique t f) (fun t => n.unique t h)
    subst k
    exact (w.marked f h).symm
  have h : ¬ ∀ c : Ink, ∃ j k, (F ⊔ H).Reachable i j ∧
      (F ⊔ H).Adj j k ∧ z s(j, k) = c := fun p => no ⟨i,b,p⟩
  push Not at h
  obtain ⟨c,h⟩ := h
  refine ⟨c,fun j r => ⟨?_,fun k e => (h _ _ r e).symm⟩⟩
  exact fun tip => False.elim (b (same_mark m n r.symm ((tip_iff m n).mp tip)))

variable [Fintype V] [DecidableRel G.Adj]

theorem Trial.exact (g : Geometry G) (m : Local.Full G F) (n : Local.Full G H)
    (w : Trial G F H z) :
    Extends G (F ⊔ H) z ↔ ¬∃ i, Saturated F H z i := by
  rw [← w.safe m n]
  have h := pair_thin g m n
  have eq : Agrees G (F ⊔ H) z z := fun _ _ _ _ => rfl
  exact ⟨fun ok => h.necessary g ok w.closed eq,
    h.sufficient g w.gap w.closed eq⟩

theorem Trial.obstruction (g : Geometry G) (m : Local.Full G F) (n : Local.Full G H)
    (w : Trial G F H z) (fail : ¬TaitColorable G) :
    ∃ i, Saturated F H z i :=
  Classical.byContradiction fun no => fail (((w.exact g m n).mpr no).finish g)

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Support
