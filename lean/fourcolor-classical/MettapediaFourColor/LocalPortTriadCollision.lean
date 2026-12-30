import MettapediaFourColor.LocalPortTriadSupply
import MettapediaFourColor.LocalPortCircuit

/-!
# A failure needs two actual sites of unanimous orientation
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
  {x : Face D} {z : Fin 5 → Face D} {p q r : Face D → Ink}

def Unanimous (D : Data G) (x : Face D) (p q r : Face D → Ink) (i : V) :=
  ∃ u v w, Meeting D i u v w ∧ u ≠ x ∧ v ≠ x ∧ w ≠ x ∧ Uniform p q r u v w

def field (D : Data G) (x : Face D) (p q r : Face D → Ink) :=
  lift D (edge x p q r) (symmetric x p q r)

variable (d : Blink.Disk H x z) (t : Triple H x z p q r)

include sphere g read d t
theorem unanimous (i : V) :
    amount G (field D x p q r) i ≠ 0 ↔ Unanimous D x p q r i := by
  constructor
  · intro neg
    obtain ⟨u,v,w,a⟩ := meeting sphere g i
    obtain ⟨b,c,e⟩ := borders read a
    unfold field at neg
    rw [carry g a] at neg
    have hu : u ≠ x := by
      rintro rfl
      exact neg (hub d.toRing d.cycle t b c e)
    have hv : v ≠ x := by
      rintro rfl
      apply neg
      rw [add_comm,add_assoc]
      exact hub d.toRing d.cycle t c e b
    have hw : w ≠ x := by
      rintro rfl
      apply neg
      rw [← add_assoc,add_comm]
      exact hub d.toRing d.cycle t e b c
    exact ⟨u,v,w,a,hu,hv,hw,Classical.byContradiction fun h =>
      neg ((off t ⟨hu,hv,b⟩ ⟨hv,hw,c⟩ ⟨hw,hu,e⟩).mpr h)⟩
  rintro ⟨u,v,w,a,hu,hv,hw,s⟩
  obtain ⟨b,c,e⟩ := borders read a
  unfold field
  rw [carry g a]
  exact fun h => (off t ⟨hu,hv,b⟩ ⟨hv,hw,c⟩ ⟨hw,hu,e⟩).mp h s

omit d t in
theorem restore {f : Face D → Face D → Ink} (s : ∀ i j, f i j = f j i)
    (live : ∀ i j, f i j ≠ 0) (m : ∀ i, amount G (lift D f s) i = 0) :
    ∃ c, Vertex.Proper H c ∧ ∀ ⦃i j⦄, H.Adj i j → c i + c j = f i j := by
  have b : Boundary G (lift D f s) 0 := by
    intro i j k l ij ik il jk jl kl
    rw [← amount_at g ij ik il jk jl kl]
    exact m i
  obtain ⟨c,h⟩ := FaceCut.integrate D sphere g b
  have ret : ∀ ⦃i j⦄, H.Adj i j → c i + c j = f i j := by
    intro i j ij
    obtain ⟨o,rfl,rfl⟩ := (read _ _).mp ij
    exact (h o).trans (along _ _ o)
  exact ⟨c,fun i j e n => live i j ((ret e).symm.trans ((ink_zero _ _).mpr n)),ret⟩

theorem pair :
    (∃ c, Vertex.Proper H c ∧ ∀ ⦃i j⦄, H.Adj i j → c i + c j = edge x p q r i j) ∨
    ∃ i j, i ≠ j ∧ Unanimous D x p q r i ∧ Unanimous D x p q r j := by
  by_cases h : ∀ i, amount G (field D x p q r) i = 0
  · exact .inl (restore sphere g read (symmetric x p q r) (clear x p q r) h)
  obtain ⟨i,hi⟩ := not_forall.mp h
  obtain ⟨j,ne,hj,_⟩ := second_source g hi
  exact .inr ⟨i,j,ne.symm,(unanimous sphere g read d t i).mp hi,
    (unanimous sphere g read d t j).mp hj⟩


end
end FourColor.Augment.Local.Port.Vertex.Tally.Triad
