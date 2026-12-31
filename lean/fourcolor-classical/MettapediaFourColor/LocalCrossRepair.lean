import MettapediaFourColor.LocalCrossSingle

/-!
# An exact one-circuit test on arbitrary pairs of openings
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

variable {x y i j : Face D}

def Clear (D : Data G) (p q : Face D → Ink) (x i : Face D) :=
  ∃ S, S x ∧ ¬ S i ∧ Simple D S ∧ ¬Rectangle (record D p q (rim D S))

include sphere in
theorem clear_iff (a : ReadsGraph D H) (first : Defect H x y p) (last : Defect H i j q) :
    Clear D p q x i ↔ Join D p q x i := by
  rw [join_iff sphere a,Push.separation first last]
  constructor
  · rintro ⟨S,u,v,_,ok⟩
    rw [boundary a] at ok
    exact ⟨S,u,v,ok⟩
  rintro ⟨S,u,v,ok⟩
  obtain ⟨B,h,k,c,sub⟩ := trim sphere u v
  refine ⟨B,h,k,c,?_⟩
  rw [← boundary a] at ok
  rintro ⟨A,C,n,r⟩
  apply ok
  refine ⟨A,C,n,?_⟩
  intro b hb e he
  obtain ⟨d,w,l,z⟩ := r b hb e he
  exact ⟨d,sub w,l,z⟩

include sphere in
theorem single_iff (a : ReadsGraph D H) (first : Defect H x y p) (e : H.Adj x y)
    (last : Defect H i j q) (f : H.Adj i j) :
    (∃ σ : Equiv.Perm Ink, ∃ r, Vertex.Proper H r ∧ Push.Mix p (σ ∘ q) r) ↔
      Clear D p q x i ∨ Clear D p q x j ∨ Clear D p q y i ∨ Clear D p q y j := by
  have front := Push.reverse_gap first
  have back := Push.reverse_gap last
  rw [between sphere a first e last f,clear_iff sphere a first last,
    clear_iff sphere a first back,clear_iff sphere a front last,clear_iff sphere a front back]

theorem realize (a : ReadsGraph D H) (first : Defect H x y p) (last : Defect H i j q)
    (ok : Clear D p q x i) :
    ∃ B, Simple D B ∧ B x ∧ ¬ B i ∧
      ∃ σ, Vertex.Proper H (Push.splice B p q σ) := by
  obtain ⟨B,u,v,h,r⟩ := ok
  rw [boundary a] at r
  exact ⟨B,h,u,v,(Push.cut_iff first last u v).mpr r⟩

include sphere in
theorem strict (a : ReadsGraph D H) (g : Geometry G)
    {s : V → F2} {U : Finset V} (state : Narrow G s U)
    (first : Defect H x y p) (last : Defect H i j q)
    (ok : Clear D p q x i) : ∃ t, Better G s t := by
  obtain ⟨_,_,_,_,_,good⟩ := realize a first last ok
  exact gain_of_tait g state (a.colour sphere g good)

def Blocked (D : Data G) (H : SimpleGraph (Face D)) :=
  ∀ (m n : G.Dart) (p q : Face D → Ink),
    Defect H (left D m) (outer D m) p → Defect H (left D n) (outer D n) q →
    ∀ B, B (left D m) → ¬ B (left D n) → Simple D B →
      Rectangle (record D p q (rim D B))

include sphere in
theorem obstruction (a : ReadsGraph D H) (g : Geometry G)
    {s : V → F2} {U : Finset V} (state : Narrow G s U)
    (fail : ¬∃ t, Better G s t) : Blocked D H := by
  intro m n p q f l B u v h
  by_contra miss
  exact fail (strict sphere a g state f l ⟨B,u,v,h,miss⟩)

end Bypass
end Moment
end
end FourColor.Augment.Local.Port.Dual
