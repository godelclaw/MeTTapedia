import MettapediaFourColor.LocalPortRegionSplice

/-!
# Alternation at a spoke

Away from its own spoke an exterior vertex has only two available
neighbours. Three changes of partner reverse the choice. A protected
pass through the spoke does not count as a change.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {K : SimpleGraph V} [DecidableRel K.Adj]
  {D : Data K} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem) (g : Geometry K)
  {F H M C : SimpleGraph V} {p : Face D → Ink} {i j k l x y : V}
namespace Five
variable {w : Fin 5 → V} {a b : Fin 5} {N : SimpleGraph V}

variable {A B E J T : SimpleGraph V} {m : V}

def Different (A B : SimpleGraph V) (x : V) := ∀ u, A.Adj x u → ¬ B.Adj x u

omit [Fintype V] [DecidableEq V] in
theorem Different.before (s : Same A B x) (t : Different B C x) :
    Different A C x := fun u e => t u (s u e)

omit [DecidableEq V] in
include g in
theorem three_changes (d : K.Adj x i) (b : Local.Full K B) (c : Local.Full K C)
    (a : Local.Full K A) (off : ¬ A.Adj x i) (off' : ¬ B.Adj x i) (off'' : ¬ C.Adj x i)
    (ab : Different A B x) (bc : Different B C x) (ce : Different C E x) :
    Different A E x := by
  intro u e
  obtain ⟨v,f⟩ := b.hit x
  obtain ⟨w,h⟩ := c.hit x
  have vu : v ≠ u := fun eq => ab u e (eq ▸ f)
  have wv : w ≠ v := fun eq => bc v f (eq ▸ h)
  rcases list_three g d (b.sub f) (a.sub e) (fun eq => off' (eq.symm ▸ f))
      (fun eq => off (eq.symm ▸ e)) vu w (c.sub h) with e|e|e
  · exact (off'' (e ▸ h)).elim
  · exact (wv e).elim
  exact ce u (e ▸ h)

omit [Fintype V] [DecidableEq V] [DecidableRel K.Adj] in
theorem other (t : Partner K F H i j) (u : x ≠ i) (v : x ≠ j) : Different F H x :=
  fun _ e => (t.off_other e u v).2

omit [Fintype V] [DecidableEq V] [DecidableRel K.Adj] in
theorem no_spoke (a : Local.Full K F) (e : F.Adj i j) (h : x ≠ j) : ¬ F.Adj x i :=
  fun f => h (a.unique f.symm e)

include sphere g in
/-- The two short tests can be answered simultaneously on the first
return. Positions are given in the order of the actual matching walk. -/
theorem first_lap (u : Local.Rim K (around D) i j k l m)
    (start : Partner K A H i j)
    (ab : Partner K A B k l) (bc : Partner K B C m i)
    (ce : Partner K C E j k) (ej : Partner K E J l m) (jt : Partner K J T i j)
    (holdJ : Same A C (around D j k)) (holdI : Same C J (around D i j)) :
    Clears D A T := by
  have r := around_rho D sphere g
  have h := Clock.remote g r u.step
  have s := Clock.remote g r u.step.step
  have di := r.near u.ij
  have dj := r.near u.jk
  have flipI : Different A T (around D i j) :=
    three_changes g di.symm ab.second bc.second ab.first
      (no_spoke ab.first start.mark.1 h.1)
      (no_spoke ab.second bc.mark.1.symm h.2.2.2.1)
      (no_spoke bc.second bc.mark.2.symm h.2.2.2.1)
      (other ab h.2.1 h.2.2.1) (other bc h.2.2.2.1 h.2.2.2.2)
      (Different.before holdI (other jt h.2.2.2.2 h.1))
  have flipJ : Different A T (around D j k) :=
    three_changes g dj.symm ce.second ej.second ab.first
      (no_spoke ab.first start.mark.1.symm s.2.2.2.1)
      (no_spoke ce.second ce.mark.2 s.1)
      (no_spoke ej.second jt.mark.1.symm s.2.2.2.1)
      (Different.before holdJ (other ce s.2.2.2.2 s.1))
      (other ej s.2.1 s.2.2.1) (other jt s.2.2.2.1 s.2.2.2.2)
  intro p t f
  apply hits_iff.mpr
  intro target
  rcases primitive sphere g start t f with a|a
  · obtain ⟨v,e⟩ := ab.first.hit (around D i j)
    exact flipI v e (a T jt.second target (start.off_arm di h.1).reachable e)
  obtain ⟨v,e⟩ := ab.first.hit (around D j k)
  exact flipJ v e (a T jt.second target (start.rev.off_arm dj s.2.2.2.1).reachable e)

end Five

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
