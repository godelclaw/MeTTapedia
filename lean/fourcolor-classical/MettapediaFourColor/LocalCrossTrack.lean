import MettapediaFourColor.LocalCrossHall

/-!
# A path with no colour rectangle supplies a repair

A set of darts may contain detours. It must include the marked dart
and support a directed return avoiding the marked edge. The table
records which ordered colour pairs occur anywhere in that set, using
the proposed opening on the left and the old one on the right.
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
def Track (D : Data G) (m : G.Dart) (T : Set G.Dart) :=
  m ∈ T ∧ Around D.toRotationSystem m (fun d => d ∉ T)

def record (D : Data G) (p q : Face D → Ink) (T : Set G.Dart) : Matrix := fun a b =>
  ∃ d ∈ T, q (left D d) = a ∧ p (outer D d) = b

def Pass (D : Data G) (m : G.Dart) (p q : Face D → Ink) :=
  ∃ T, Track D m T ∧ ¬ Rectangle (record D p q T)

theorem mono {b c : G.Dart → Prop} (h : Around D.toRotationSystem m b)
    (step : ∀ i, ¬ b i → ¬ c i) : Around D.toRotationSystem m c := by
  have aux {i j} (a : Relation.ReflTransGen (Step D.toRotationSystem m b) i j) :
      Relation.ReflTransGen (Step D.toRotationSystem m c) i j := by
    induction a with
    | refl => exact .refl
    | tail _ e ih =>
      obtain ⟨d,o,k,rfl,rfl⟩ := e
      exact ih.tail ⟨d,o,step d k,rfl,rfl⟩
  exact aux h

theorem pass_iff : Pass D m p q ↔ ∃ σ : Equiv.Perm Ink, Success D m p (σ ∘ q) := by
  constructor
  · rintro ⟨T,⟨front,track⟩,no⟩
    obtain ⟨σ,avoid⟩ := (hall _).mpr no
    have allowed (d : G.Dart) (hd : d ∈ T) : ¬ block D p (σ ∘ q) d :=
      fun h => avoid _ ⟨d,hd,rfl,Eq.symm h⟩
    exact ⟨σ,allowed m front,mono track (fun i a => allowed i (not_not.mp a))⟩
  rintro ⟨σ,h,k⟩
  let T := {d | ¬ block D p (σ ∘ q) d}
  refine ⟨T,⟨h,mono k (fun i a b => b a)⟩,(hall _).mp ⟨σ,?_⟩⟩
  rintro _ ⟨d,h,rfl,k⟩
  exact h k.symm

include sphere in
theorem repair (a : ReadsGraph D H) (d : Defect H (left D m) (outer D m) p)
    (e : Defect H (left D m) (outer D m) q) :
    Pass D m p q ↔ ∃ σ : Equiv.Perm Ink, ∃ r, Vertex.Proper H r ∧ Push.Mix p (σ ∘ q) r ∧
        r (left D m) = σ (q (left D m)) ∧ r (outer D m) = p (outer D m) := by
  rw [pass_iff]
  exact exists_congr fun σ => recover sphere a d (Push.relabel e σ)

include sphere in
theorem gain (a : ReadsGraph D H) (g : Geometry G)
    {s : V → F2} {U : Finset V} (state : Narrow G s U)
    (d : Defect H (left D m) (outer D m) p) (e : Defect H (left D m) (outer D m) q)
    (path : Pass D m p q) : ∃ t, Better G s t := by
  obtain ⟨_,r,ok,_⟩ := (repair sphere a d e).mp path
  exact gain_of_tait g state (a.colour sphere g ok)

theorem loop (a : ReadsGraph D H) (d : Defect H (left D m) (outer D m) p)
    (T : Set G.Dart) : OneLoop (record D p p T) (p (left D m)) := by
  rintro i ⟨k,_,rfl,u⟩
  rcases d.2 ((a _ _).mpr ⟨k,rfl,rfl⟩) u.symm with ⟨l,_⟩|⟨_,r⟩
  · exact congrArg p l
  exact u.symm.trans (congrArg p r)

theorem pressure (a : ReadsGraph D H) (d : Defect H (left D m) (outer D m) p) :
    ¬ Pass D m p p ↔
      ∀ T, Track D m T → ∃ S : Finset Ink, p (left D m) ∈ S ∧
        ∀ i ∈ S, ∀ j, j = p (left D m) ∨ j ∉ S → record D p p T i j := by
  simp only [Pass,not_exists,not_and,not_not]
  exact forall_congr' fun T => imp_congr_right fun _ => partition (loop a d T)

end Bypass
end Moment
end
end FourColor.Augment.Local.Port.Dual
