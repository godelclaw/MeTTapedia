import MettapediaFourColor.LocalPortTriadLinear

/-!
# A common sphere for ternary combinations from different openings
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally.Triad
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Dual.Moment Binary.Restore
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24BridgelessFaceTwoSided
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem) (g : Geometry G)
  {H : SimpleGraph (Face D)} (read : ReadsGraph D H)
  {I : Type} [Fintype I] {F : I → Face D → Face D → Trit} {c : I → Trit}
  {f : Face D → Face D → Trit}
include sphere g read

def ZeroAt (D : Data G) (f : Face D → Face D → Trit) (i : V) :=
  ∃ u v w, Meeting D i u v w ∧ orientation f u v w = 0

def Realised {W : Type} (H : SimpleGraph W) (f : W → W → Trit) :=
  ∃ b, Vertex.Proper H b ∧ ∀ ⦃i j⦄, H.Adj i j → b i + b j = decode f i j

omit sphere g read in
theorem decoded_symm {W : Type} {t : W → W → Trit} (e : ∀ i j, t i j = t j i) (i j : W) :
    decode t i j = decode t j i :=
  congrArg dye (e i j)

theorem realises (h : Conserves H f) (s : ∀ i j, f i j = f j i) :
    Realised H f ↔ Regular H f := by
  constructor
  · rintro ⟨b,_,r⟩
    exact necessary h r
  intro b
  have p := decoded_symm s
  have a := closed sphere g read p ((reads h).mpr b)
  obtain ⟨t,k⟩ := FaceCut.integrate D sphere g a
  have r : ∀ ⦃i j⦄, H.Adj i j → t i + t j = decode f i j := by
    intro i j ij
    obtain ⟨o,rfl,rfl⟩ := (read _ _).mp ij
    exact (k o).trans (along _ _ o)
  exact ⟨t, fun i j ij z => bright _ ((r ij).symm.trans ((ink_zero _ _).mpr z)),r⟩

theorem dichotomy (h : Conserves H f) (s : ∀ i j, f i j = f j i) :
    Realised H f ∨ ∃ i j, i ≠ j ∧ ZeroAt D f i ∧ ZeroAt D f j := by
  let m := lift D (decode f) (decoded_symm s)
  have miss (i : V) (ne : amount G m i ≠ 0) : ZeroAt D f i := by
    obtain ⟨u,v,w,a⟩ := meeting sphere g i
    obtain ⟨e,j,k⟩ := borders read a
    refine ⟨u,v,w,a,?_⟩
    by_contra away
    exact ne ((carry g a (decoded_symm s)).trans ((trace _ _ _ (h e j k)).mpr away))
  by_cases z : ∀ i, amount G m i = 0
  · exact .inl (restore sphere g read (decoded_symm s) (fun _ _ => bright _) z)
  obtain ⟨i,hi⟩ := not_forall.mp z
  obtain ⟨j,ne,hj,_⟩ := second_source g hi
  exact .inr ⟨i,j,ne.symm,miss i hi,miss j hj⟩

theorem zero_pair (h : ∀ s, Conserves H (F s)) (e : ∀ s i j, F s i j = F s j i)
    (c : I → Trit) : Realised H (combine F c) ∨ ∃ i j, i ≠ j ∧
        ZeroAt D (combine F c) i ∧ ZeroAt D (combine F c) j :=
  dichotomy sphere g read (weighted h c) (reflect e c)


end
end FourColor.Augment.Local.Port.Vertex.Tally.Triad
