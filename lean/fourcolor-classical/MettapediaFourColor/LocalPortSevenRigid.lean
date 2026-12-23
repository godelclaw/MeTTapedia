import MettapediaFourColor.LocalPortSevenVisits

/-!
# The three boundary readings at a solitary opening

Normalize the first three colours. If a legal four-port tour is
confined to its first position, the trace has exactly three possible
normalized words. All three are reached from the same starting field.
-/
namespace FourColor.Augment.Local.Port.Dual
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24OrbitFaceCyclicOrder GoertzelV24BridgelessFaceTwoSided
open GoertzelV24TwoDefectParity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
  {u : Face D} {m n : G.Dart} {p q : Face D → Ink} {f h : Sym2 V → Ink}

open RimWord Seven
variable {d : I → G.Dart} {w : W}
namespace Cycle

variable (g : Geometry G)
include sphere g

theorem Few.rigid (c : Cycle D u d) (few : Few D u m f)
    (x : Offered D u m f d w) (a : freeAt w 0) :
    ∃ v, Offered D u m f d v ∧ (v = arm₁ ∨ v = arm₂ ∨ v = Seven.loop) ∧
      ∀ i j, v i = v j ↔ w i = w j := by
  obtain ⟨v,y,b,_,_,_,names⟩ := Few.layout_of sphere g few c x a
  have t := Few.short sphere g c few
  have z : freeAt v 0 := (sole_iff (t.full y)).mpr (fun j e =>
    (sole_iff (t.full x)).mp a j ((names _ _).mp e))
  have one (j) (h : Sole v j) : j = 0 :=
    Few.unique sphere g few c y ((sole_iff (t.full y)).mpr h) z
  refine ⟨v,y,?_,names⟩
  rcases b.2.2.2 one with e|e|e|e|e
  · have s : Offered D u m f d odd₁ := funext e ▸ y
    obtain ⟨_,l,r⟩ := t.reply s odd_step.1
    exact (Few.no_three sphere g few c _ l r).elim
  · have s : Offered D u m f d odd₂ := funext e ▸ y
    obtain ⟨_,l,r⟩ := t.reply s odd_step.2
    exact (Few.no_three sphere g few c _ l r).elim
  · exact .inl (funext e)
  · exact .inr (.inl (funext e))
  exact .inr (.inr (funext e))

theorem Few.three (c : Cycle D u d) (few : Few D u m f)
    (x : Model D u p (d 0) f) (pos : d 0 = m) :
    Offered D u m f d arm₁ ∧ Offered D u m f d arm₂ ∧ Offered D u m f d Seven.loop := by
  subst m
  have start : Offered D u (d 0) f d (word D d p) := ⟨_,⟨_,_,x,.refl⟩,rfl⟩
  obtain ⟨v,y,which,_⟩ := Few.rigid sphere g c few start (available sphere c x)
  have t := Few.short sphere g c few
  have mid : Offered D u (d 0) f d Seven.loop := by
    rcases which with rfl|rfl|rfl
    · obtain ⟨_,l,r⟩ := t.reply y arm_step.1
      exact funext (r.resolve_right (Few.no_two sphere g few c _ l)) ▸ l
    · obtain ⟨_,l,r⟩ := t.reply y arm_step.2
      exact funext (r.resolve_right (Few.no_two sphere g few c _ l)) ▸ l
    exact y
  obtain ⟨_,l,r⟩ := t.reply mid loop_step.1
  obtain ⟨_,a,b⟩ := t.reply mid loop_step.2
  exact ⟨funext (r.resolve_right (Few.no_one sphere g few c _ l)) ▸ l,
    funext (b.resolve_right (Few.no_one sphere g few c _ a)) ▸ a,mid⟩

/-- Each consecutive triple beyond the opening uses three distinct colours. -/
theorem Few.triples (c : Cycle D u d) (few : Few D u m f) (x : Offered D u m f d w)
    (a : freeAt w 0) :
    w 1 ≠ w 3 ∧ w 4 ≠ w 6 ∧ w 0 ≠ w 1 ∧ w 0 ≠ w 6 := by
  obtain ⟨v,_,cases,names⟩ := Few.rigid sphere g c few x a
  simp only [ne_eq,← names]
  rcases cases with rfl|rfl|rfl <;> decide +kernel

end Cycle

end
end FourColor.Augment.Local.Port.Dual
