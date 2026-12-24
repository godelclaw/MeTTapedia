import MettapediaFourColor.LocalPortRegionCut

/-!
# Changing a matching by a cut of actual faces

Every other perfect matching occurs by such a cut. Thus there
is no implicit restriction to contractible sets of faces or
to changing a single circuit. The independent selection question
is whether one can choose the cut using only local triangles and
the parities of the resulting regions.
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
variable {B : Face D → F2}

omit [Fintype V] [DecidableEq V] [DecidableRel K.Adj] in
theorem difference (m : Local.Full K M) (h : Local.Full K H) :
    Alternates K M (exchange M H) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i j e
    rcases e with q|q
    · exact m.sub q.1
    exact h.sub q.1
  · intro i j k e f
    refine .inl ⟨f,fun r => ?_⟩
    rcases e with q|q
    · exact q.2 ((m.unique f q.1) ▸ r)
    exact q.2 ((h.unique r q.1) ▸ f)
  · intro i j e
    obtain ⟨k,v⟩ := h.hit i
    have d : ¬ M.Adj i k := by
      intro r
      rcases e with q|q
      · exact q.2 ((m.unique r q.1) ▸ v)
      exact q.2 ((h.unique v q.1) ▸ r)
    exact ⟨k,.inr ⟨v,d⟩,d⟩
  intro i j k a b
  exact h.unique ((a.1.resolve_left fun z => a.2 z.1).1)
    ((b.1.resolve_left fun z => b.2 z.1).1)

include sphere g in
theorem reach (m : Local.Full K M) (h : Local.Full K H) :
    ∃ B, Legal D M B ∧ exchange M (free D B) = H := by
  have c : Boundary K (inkOff M (1,0) + inkOff H (1,0)) 0 := by
    simpa only [zero_add] using (m.off g (1,0)).add (h.off g (1,0))
  obtain ⟨p,s⟩ := FaceCut.integrate D sphere g c
  let B := fun i => (p i).1
  have cut : free D B = exchange M H := by
    ext i j
    by_cases e : K.Adj i j
    · let d : K.Dart := ⟨(i,j),e⟩
      have read := congrArg Prod.fst (s d)
      change B (left D d) + B (outer D d) =
        (inkOff M (1,0) s(i,j) + inkOff H (1,0) s(i,j)).1 at read
      have same : ∀ a b : F2, a ≠ b ↔ a+b ≠ 0 := by decide +kernel
      change (free D B).Adj d.fst d.snd ↔ _
      rw [free_at d,same,read]
      simp only [inkOff,mem_edgeSet,exchange,sup_adj,sdiff_adj]
      by_cases a : M.Adj i j <;> by_cases b : H.Adj i j <;> simp [a,b]
    refine ⟨fun u => (e u.1).elim,?_⟩
    rintro (u|u)
    · exact (e (m.sub u.1)).elim
    exact (e (h.sub u.1)).elim
  refine ⟨B,(legal_iff sphere g m).mpr (by rw [cut]; exact difference m h),?_⟩
  rw [cut]
  ext i j
  simp only [exchange,sup_adj,sdiff_adj]
  tauto

include sphere g in
theorem Legal.repair (l : Legal D M B) (m : Local.Full K M) :
    Clean D (exchange M (free D B)) ↔ Ready K (exchange M (free D B)) :=
  clean_iff sphere g (((legal_iff sphere g m).mp l).full m)

include sphere g in
theorem Legal.gain (l : Legal D M B) (m : Local.Full K M)
    (test : Clean D (exchange M (free D B)))
    {z : V → F2} {U : Finset V} (state : Narrow K z U) :
    ∃ t, Better K z t := by
  obtain ⟨r,_,n,off⟩ := (l.repair sphere g m).mp test
  exact gain_of_tait g state (duet_finish g r n off)

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
