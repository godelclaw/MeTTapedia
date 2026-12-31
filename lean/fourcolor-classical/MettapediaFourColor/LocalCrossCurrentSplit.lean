import MettapediaFourColor.LocalCrossTrack

/-!
# Two distinct openings and an arbitrary separating current

A circulation in the cubic graph is tested against every potential
on vertices and edges. Thus cancellation is required at every vertex
and also between opposite darts of each edge. Only positive traversals
enter the four-colour interface. The terminals on the two sides can
be at arbitrary distance.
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

open Sign.Net (positions sides difference kernel_right)
variable {x y i j : Face D}

def Closed (D : Data G) (w : G.Dart → ℚ) :=
  ∀ a, w ⬝ᵥ positions D.toRotationSystem a = 0

def Separates (D : Data G) (x i : Face D) (w : G.Dart → ℚ) :=
  ∀ t : Face D → ℚ, sides D.toRotationSystem t = w → t i < t x

def Join (D : Data G) (p q : Face D → Ink) (x i : Face D) :=
  ∃ w, Closed D w ∧ Separates D x i w ∧ ¬ Rectangle (record D p q {d | 0 < w d})

include sphere in
theorem test (t : Face D → ℚ) (lt : t i < t x) :
    Separates D x i (sides D.toRotationSystem t) := by
  intro u h
  have z := kernel_right D.toRotationSystem sphere (u - t) (by rw [map_sub,h,sub_self]) x i
  simp only [Pi.sub_apply] at z
  linarith

include sphere in
theorem join_iff (a : ReadsGraph D H) :
    Join D p q x i ↔ ∃ σ : Equiv.Perm Ink, ¬ Push.From H p (σ ∘ q) x i := by
  constructor
  · rintro ⟨w,z,split,free⟩
    obtain ⟨σ,avoid⟩ := (hall _).mpr free
    obtain ⟨t,h⟩ := Sign.Net.Crossing.integrate D.toRotationSystem sphere w z
    have le {k} (path : Push.From H p (σ ∘ q) x k) : t x ≤ t k := by
      induction path with
      | refl => exact le_rfl
      | tail _ e ih =>
        obtain ⟨d,rfl,rfl⟩ := (a _ _).mp e.1
        apply ih.trans
        by_contra! less
        refine avoid _ ⟨d,?_,rfl,Eq.symm e.2⟩
        change 0 < w d
        rw [← h]
        exact sub_pos.mpr less
    exact ⟨σ,fun path => (split t h).not_ge (le path)⟩
  rintro ⟨σ,miss⟩
  let t (j : Face D) : ℚ := if Push.From H p (σ ∘ q) x j then 1 else 0
  have lt : t i < t x := by simp [t,miss,Relation.ReflTransGen.refl]
  refine ⟨sides D.toRotationSystem t,fun b => ?_,test sphere t lt,(hall _).mp ⟨σ,?_⟩⟩
  · rw [dotProduct_comm]
    exact difference _ _ _
  rintro _ ⟨d,u,rfl,h⟩
  change 0 < t (left D d) - t (outer D d) at u
  have step : Push.From H p (σ ∘ q) x (left D d) →
      Push.From H p (σ ∘ q) x (outer D d) :=
    fun path => path.tail ⟨(a _ _).mpr ⟨d,rfl,rfl⟩,h.symm⟩
  unfold t at u
  split_ifs at u <;> first | norm_num at u; done | tauto

include sphere in
theorem between (a : ReadsGraph D H) (first : Defect H x y p) (e : H.Adj x y)
    (last : Defect H i j q) (f : H.Adj i j) :
    (∃ σ : Equiv.Perm Ink, ∃ r, Vertex.Proper H r ∧ Push.Mix p (σ ∘ q) r) ↔
      Join D p q x i ∨ Join D p q x j ∨ Join D p q y i ∨ Join D p q y j := by
  simp_rw [Push.copy_iff first e (Push.relabel last _) f,join_iff sphere a]
  constructor
  · rintro ⟨σ,miss⟩
    by_contra! h
    exact miss ⟨⟨h.1 σ,h.2.1 σ⟩,h.2.2.1 σ,h.2.2.2 σ⟩
  rintro (⟨σ,h⟩|⟨σ,h⟩|⟨σ,h⟩|⟨σ,h⟩)
  · exact ⟨σ,fun a => h a.1.1⟩
  · exact ⟨σ,fun a => h a.1.2⟩
  · exact ⟨σ,fun a => h a.2.1⟩
  exact ⟨σ,fun a => h a.2.2⟩

end Bypass
end Moment
end
end FourColor.Augment.Local.Port.Dual
