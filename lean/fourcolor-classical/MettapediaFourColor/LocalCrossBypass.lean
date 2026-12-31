import MettapediaFourColor.LocalCrossAlternative
import MettapediaFourColor.LocalPortPushRotate
import MettapediaFourColor.LocalPortMomentGain

/-!
# Two complete colour assignments and one directed bypass

An oriented dart is free for travel in the cubic graph exactly when
copying the new assignment at its left face will not request a change
at the other face. The bypass omits the bad edge. Its direction selects
which endpoint of the dual edge receives the new assignment.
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

namespace Moment

variable {H : SimpleGraph (Face D)}

namespace Bypass
open Sign.Net.Crossing
def block (D : Data G) (p q : Face D → Ink) (d : G.Dart) :=
  q (left D d) = p (outer D d)

def Success (D : Data G) (m : G.Dart) (p q : Face D → Ink) :=
  ¬ block D p q m ∧ Around D.toRotationSystem m (block D p q)

theorem travel (a : ReadsGraph D H) (apart : ¬ block D p q m) :
    Push.From H p q (left D m) (outer D m) ↔
      Across D.toRotationSystem m (block D p q) := by
  constructor
  · intro step
    unfold Across
    change Relation.ReflTransGen (Seek D.toRotationSystem m (block D p q))
      (left D m) (outer D m)
    have aux {w} (h : Push.From H p q (left D m) w) :
        Relation.ReflTransGen (Seek D.toRotationSystem m (block D p q)) (left D m) w := by
      induction h with
      | refl => exact .refl
      | tail _ e ih =>
        obtain ⟨d,rfl,rfl⟩ := (a _ _).mp e.1
        by_cases dr : d = m.symm
        · subst d
          exact .refl
        exact ih.tail ⟨d,⟨fun h => apart (h ▸ (show block D p q d from e.2)),dr⟩,e.2,rfl,rfl⟩
    exact aux step
  intro path
  have aux {i j} (h : Relation.ReflTransGen (Seek D.toRotationSystem m (block D p q)) i j) :
      Push.From H p q i j := by
    induction h with
    | refl => exact .refl
    | tail _ e ih =>
      obtain ⟨d,_,k,rfl,rfl⟩ := e
      exact ih.tail ⟨(a _ _).mpr ⟨d,rfl,rfl⟩,k⟩
  exact aux path

include sphere in
theorem recover (a : ReadsGraph D H) (d : Defect H (left D m) (outer D m) p)
    (e : Defect H (left D m) (outer D m) q) :
    Success D m p q ↔
      ∃ r, Vertex.Proper H r ∧ Push.Mix p q r ∧
        r (left D m) = q (left D m) ∧ r (outer D m) = p (outer D m) := by
  have edge := (a _ _).mpr ⟨m,rfl,rfl⟩
  constructor
  · rintro ⟨gap,path⟩
    have miss : ¬ Push.From H p q (left D m) (outer D m) :=
      fun h => (bypass_iff _ sphere _ _).mp path ((travel a gap).mp h)
    have safe : Push.Safe H p q (left D m) := by
      intro i j ij fi fj eq
      rcases e.2 ij eq with ⟨_,rfl⟩|⟨rfl,_⟩
      · exact miss fj
      exact miss fi
    obtain ⟨r,ok,mix,t⟩ := (Push.from_end d).mpr safe
    exact ⟨r,ok,mix,t,(mix _).resolve_right (fun k => ok edge (t.trans (e.1.trans k.symm)))⟩
  rintro ⟨r,ok,mix,t,u⟩
  have gap : ¬ block D p q m := fun b => ok edge (t.trans (Eq.trans b u.symm))
  refine ⟨gap,(bypass_iff _ sphere _ _).mpr fun path => ?_⟩
  have forced := Push.forced ok mix t ((travel a gap).mpr path)
  exact ok edge (t.trans (e.1.trans forced.symm))

include sphere in
theorem rotate (a : ReadsGraph D H) (d : Defect H (left D m) (outer D m) p) (σ : Ink ≃ Ink) :
    (∃ r, Vertex.Proper H r ∧ Push.Mix p (σ ∘ p) r) ↔
      Success D m p (σ ∘ p) ∨ Success D m.symm p (σ ∘ p) := by
  have e := Push.relabel d σ
  have edge := (a _ _).mpr ⟨m,rfl,rfl⟩
  rw [recover sphere a d e,recover (m := m.symm) sphere a (Push.reverse_gap d) (Push.reverse_gap e)]
  constructor
  · rintro ⟨r,h,k⟩
    rcases k (left D m) with l|l
    · exact .inr ⟨r,h,k,(k _).resolve_left (fun u => h edge (l.trans (d.1.trans u.symm))),l⟩
    exact .inl ⟨r,h,k,l,(k _).resolve_right (fun u => h edge (l.trans (e.1.trans u.symm)))⟩
  rintro (⟨r,h,k,_⟩|⟨r,h,k,_⟩) <;> exact ⟨r,h,k⟩

end Bypass
end Moment
end
end FourColor.Augment.Local.Port.Dual
