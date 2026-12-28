import MettapediaFourColor.LocalPortOverlapShore

/-!
# The parity of one end detects a separation by a single edge
-/
namespace FourColor.Augment.Local.Port.Dual.Overlap
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24BridgelessFaceTwoSided GoertzelV24TwoDefectParity
open Height.Flood Moment.Chamber Moment.Chamber.Layer Moment.Chamber.Layer.Batch
open Moment.Chamber.SideBit.Junction
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} {sph : BridgelessSphericalCubicMapData D.toRotationSystem}
  (g : Geometry G) {H K : SimpleGraph (Face D)} {a b c : Face D → F2}

variable {F L : SimpleGraph V} {x y : V}

def Except (F L : SimpleGraph V) (x y : V) :=
  ∀ ⦃i j⦄, L.Adj i j → ¬F.Adj i j → (i = x ∧ j = y) ∨ (i = y ∧ j = x)

omit [Fintype V] [DecidableEq V] in
theorem Except.swap (h : Except F L x y) : Except F L y x :=
  fun _ _ e r => (h e r).symm

theorem crossing (ok : EvenParts L) (gap : Except F L x y)
    {S : Finset V} (cl : Sealed F S) (bad : ¬ Even S.card) :
    (x ∈ S ∧ y ∉ S) ∨ (y ∈ S ∧ x ∉ S) := by
  by_contra n
  apply bad
  refine sealed_count ok (fun i j e a => ?_)
  by_contra b
  rcases gap e (fun t => b (cl t a)) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact n (.inl ⟨a,b⟩)
  exact n (.inr ⟨a,b⟩)

theorem odd_away (ok : EvenParts L) (gap : Except F L x y)
    (miss : ¬ EvenParts F) : ¬Even (part F x).card := by
  have two (i) (bad : ¬Even (part F i).card) (absent : x ∉ part F i) :
      y ∈ part F i := by
    rcases crossing ok gap (sealed_part F i) bad with t|t
    · exact (absent t.1).elim
    exact t.1
  intro good
  apply miss
  intro i
  change Even (part F i).card
  by_contra bad
  have absent : x ∉ part F i := by
    intro h
    apply bad
    have e : part F i = part F x := by
      ext j
      rw [member,member]
      exact ⟨(member.mp h).symm.trans,(member.mp h).trans⟩
    rwa [e]
  have hits := two i bad absent
  let S := Finset.univ \ part F i
  have sealedS : Sealed F S := by
    intro l r e a
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun t => ?_⟩
    exact (Finset.mem_sdiff.mp a).2 (sealed_part F i e.symm t)
  have xs : x ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,absent⟩
  have ys : y ∉ S := fun h => (Finset.mem_sdiff.mp h).2 hits
  have inside : part F x ⊆ S := fun _ h => sealedS.path (member.mp h) xs
  have count : Even (S \ part F x).card := by
    by_contra odd
    have cl : Sealed F (S \ part F x) := by
      intro l r e t
      obtain ⟨u,v⟩ := Finset.mem_sdiff.mp t
      exact Finset.mem_sdiff.mpr ⟨sealedS e u,fun h => v (sealed_part F x e.symm h)⟩
    rcases crossing ok gap cl odd with h|h
    · exact (Finset.mem_sdiff.mp h.1).2 (member.mpr (.refl _))
    exact ys (Finset.mem_sdiff.mp h.1).1
  have whole : Even (Finset.univ : Finset V).card :=
    sealed_count ok (fun _ _ _ _ => Finset.mem_univ _)
  have e := Finset.card_sdiff_add_card_eq_card inside
  have f : S.card + (part F i).card = (Finset.univ : Finset V).card :=
    Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)
  simp only [Nat.even_iff] at whole good bad count
  omega

end
end FourColor.Augment.Local.Port.Dual.Overlap
