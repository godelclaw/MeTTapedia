import MettapediaFourColor.LocalSupportFill

/-!
# Crossing every mark by one even subgraph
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

variable {d z : Sym2 V → Ink}

/-- A binary cycle, possibly disconnected, using each common edge. -/
structure Crossing (G F H : SimpleGraph V) (d : Sym2 V → Ink) : Prop where
  closed : Boundary G d 0
  bit : ∀ ⦃i j⦄, G.Adj i j → Bit (1, 0) (d s(i, j))
  onMark : ∀ ⦃i j⦄, F.Adj i j → H.Adj i j → d s(i, j) = (1, 0)

theorem Crossing.outside (p : Crossing G F H d) (e : (G \ (F ⊔ H)).Adj i j) :
    (duet F H + d) s(i, j) ≠ 0 ∧ (duet F H + d) s(i, j) ≠ (1, 0) := by
  obtain ⟨f,h⟩ := not_or.mp (show ¬(F.Adj i j ∨ H.Adj i j) from e.2)
  rw [Pi.add_apply,duet_read,ite_eq_right f,ite_eq_right h]
  rcases p.bit e.1 with eq|eq <;> rw [eq] <;> decide

variable [Fintype V] [DecidableRel G.Adj]

theorem Crossing.trial (g : Geometry G) (m : Local.Full G F) (n : Local.Full G H)
    (p : Crossing G F H d) : Trial G F H (duet F H + d) := by
  refine ⟨by simpa only [zero_add] using (duet_conserved g m n).add p.closed,
    fun _ _ e => (p.outside e).1,?_⟩
  intro i j f h
  rw [Pi.add_apply,(duet_zero ..).mpr ⟨f,h⟩,zero_add,p.onMark f h]
  decide

/-- If all gaps omit the same colour, its matching is a phase choice. -/
theorem one_colour (g : Geometry G) (m : Local.Full G F) (n : Local.Full G H)
    (s : Sound G z) (avoid : ∀ ⦃i j⦄, (G \ (F ⊔ H)).Adj i j → z s(i, j) ≠ (1, 0)) :
    CanSwitch G F H := by
  have full := s.ready g (a := (0,1)) (b := (1, 0)) (by decide) (by decide) (by decide)
  have c : Choice F H z (fun _ => (1, 0)) := by
    refine ⟨fun _ => by decide,fun _ _ _ => rfl,?_⟩
    intro i
    obtain ⟨j,e,h⟩ := full.1.hit i
    have eq := h.resolve_left (s.2 e)
    exact ⟨j,Classical.byContradiction fun k => avoid ⟨e,k⟩ eq,eq⟩
  obtain ⟨S,cl,own⟩ := c.phase g s m n
  obtain ⟨l,_,_⟩ := swap m n cl
  refine ⟨S,cl,?_⟩
  obtain ⟨_,N,v,r⟩ := full
  exact ⟨l,N,v,fun _ _ f => r _ _ ⟨l.sub f,.inr (own f)⟩⟩

theorem Crossing.sufficient (g : Geometry G) (m : Local.Full G F) (n : Local.Full G H)
    (p : Crossing G F H d) (avoid : ¬∃ i, Saturated F H (duet F H + d) i) :
    CanSwitch G F H := by
  obtain ⟨z,s,fix⟩ := ((p.trial g m n).exact g m n).mpr avoid
  apply one_colour g m n s
  intro i j e
  rw [fix e.1 e.2]
  exact (p.outside e).2

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Support
