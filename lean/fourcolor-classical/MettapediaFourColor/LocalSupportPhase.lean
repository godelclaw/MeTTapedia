import MettapediaFourColor.LocalSupportChoice

/-!
# Local two-colour palettes are equivalent to a simultaneous switch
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

variable {z : Sym2 V → Ink} {a : V → Ink} {u : Ink}

/-- A spare colour at the common edges can be chosen independently
of every component palette. -/
def Spare (F H : SimpleGraph V) (z : Sym2 V → Ink) :=
  ∃ u : Ink, u ≠ 0 ∧ ∀ ⦃i j⦄, F.Adj i j → H.Adj i j → z s(i, j) ≠ u

def CanSwitch (G F H : SimpleGraph V) :=
  ∃ S, Whole F H S ∧ Ready G (sew S H F)

variable [Fintype V] [DecidableRel G.Adj]

/-- F now has one colour per component. Wherever this is the spare
colour, replace the spare matching by H. Both are closed on that region. -/
theorem disjoin (g : Geometry G) (m : Local.Full G F) (n : Local.Full G H)
    (s : Sound G z) (free : Spare F H z)
    (own : ∀ ⦃i j⦄, F.Adj i j → z s(i, j) = a i)
    (along : ∀ ⦃i j⦄, H.Adj i j → a i = a j) : Ready G F := by
  obtain ⟨u,nz,sp⟩ := free
  let T := fun i => a i = u
  have b := s.full g nz
  have eq : (read H : Mask G T) = read (inkPair G z u) := by
    funext e
    apply propext
    refine iff_of_false (fun h => e.right ((along h).symm.trans e.left)) ?_
    intro h
    obtain ⟨j,f⟩ := m.hit _
    have same := (own f).trans (show _ from e.left)
    have r := b.unique (show (inkPair G z u).Adj _ j from ⟨m.sub f,.inr same⟩) h
    apply e.right
    change a _ = u
    rw [← r,← own f.symm,Sym2.eq_swap]
    exact same
  refine ⟨m,_,Region.Cut.join (covers n) (covers b) eq,?_⟩
  rintro i j f (⟨t,h⟩|⟨t,q⟩)
  · apply sp f h
    exact (own f).trans (t.elim id fun e => (along h).trans e)
  exact t (.inl ((own f).symm.trans (q.2.resolve_left (s.2 q.1))))

theorem sufficient (g : Geometry G) (m : Local.Full G F) (n : Local.Full G H)
    (s : Sound G z) (o : Omitted G F H z) (free : Spare F H z) :
    CanSwitch G F H := by
  obtain ⟨a,c⟩ := o.choose g s
  obtain ⟨S,cl,own⟩ := c.phase g s m n
  obtain ⟨l,r,_⟩ := swap m n cl
  refine ⟨S,cl,disjoin g l r s ?_ own ?_⟩
  · obtain ⟨u,nz,sp⟩ := free
    refine ⟨u,nz,?_⟩
    intro i j e h
    have d : F.Adj i j ∧ H.Adj i j := by
      simp only [sew] at e h
      tauto
    exact sp d.1 d.2
  rintro i j (⟨_,e⟩|⟨_,e⟩)
  · exact c.same (Adj.reachable (.inl e))
  exact c.same (Adj.reachable (.inr e))

theorem exact_switch (g : Geometry G) (m : Local.Full G F) (n : Local.Full G H) :
    CanSwitch G F H ↔ ∃ z, Sound G z ∧ Omitted G F H z ∧ Spare F H z := by
  refine ⟨?_,fun ⟨_,s,o,e⟩ => sufficient g m n s o e⟩
  rintro ⟨S,_,l,P,r,d⟩
  refine ⟨duet (sew S H F) P,⟨duet_conserved g l r,?_⟩,?_,?_⟩
  · intro i j _ zero
    obtain ⟨e,h⟩ := (duet_zero ..).mp zero
    exact d _ _ e h
  · intro i
    refine ⟨(0,1),by decide,?_⟩
    intro j _ k e
    have no : ¬ (sew S H F).Adj j k := by
      rintro (⟨_,h⟩|⟨_,h⟩)
      · exact e.2 (.inr h)
      exact e.2 (.inl h)
    simp [duet_read,no]
  refine ⟨(1,0),by decide,?_⟩
  intro i j f h
  have onSite : (sew S H F).Adj i j := by simp only [sew]; tauto
  simp [duet_read,onSite]

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Support
