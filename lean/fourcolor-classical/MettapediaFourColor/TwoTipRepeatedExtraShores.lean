import MettapediaFourColor.TwoTipRepeatedExtraCut
import MettapediaFourColor.InducedFourCycleShores

/-!
# The repeated-extra cut has proper connected actual shores

Separated tips supply an induced quadrilateral embedding. The general
spherical shore theorem then gives connected induced graphs and exclusive
source vertices on both sides. This strengthens the face-side cut to
genuine smaller vertex shores, without assuming successful cap fillings.
-/
namespace FourColor.TwoTipRepeatedExtraShores

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24CubicSmallBoundaryCycle
open TwoTipRepeatedExtraCut

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (N : TwoTipFourRecognition.Form G) (shared : extra N = otherExtra N)
  (positive : 1 ≤ N.k) (proper : N.k ≤ 3)

def point : Fin 4 → V := ![N.d.fst,first N,extra N,second N]

include shared in
theorem injective : Function.Injective (point N) := by
  have ab := (first_edge N).ne
  have bc := (extra_edge N).ne
  have cd : extra N ≠ second N := (shared.symm ▸ (other_extra_edge N).ne).symm
  have ad := (second_edge N).ne
  have ac := (extra_ne_hub N).symm
  have bd := tips_distinct N
  intro i j same
  fin_cases i <;> fin_cases j
  all_goals first
    | rfl
    | exact (ab same).elim
    | exact (ab same.symm).elim
    | exact (bc same).elim
    | exact (bc same.symm).elim
    | exact (cd same).elim
    | exact (cd same.symm).elim
    | exact (ad same).elim
    | exact (ad same.symm).elim
    | exact (ac same).elim
    | exact (ac same.symm).elim
    | exact (bd same).elim
    | exact (bd same.symm).elim

def cycle : cycleGraph 4 ↪g G where
  toFun := point N
  inj' := injective N shared
  map_rel_iff' := by
    have ab := first_edge N
    have bc := extra_edge N
    have cd : G.Adj (extra N) (second N) := shared.symm ▸ (other_extra_edge N).symm
    have ad := second_edge N
    have ac := hub_extra_not_adjacent N
    have bd := tips_not_adjacent N positive proper
    intro i j
    fin_cases i <;> fin_cases j
    all_goals first
      | exact ⟨fun _ => by decide,fun _ => ab⟩
      | exact ⟨fun _ => by decide,fun _ => ab.symm⟩
      | exact ⟨fun _ => by decide,fun _ => bc⟩
      | exact ⟨fun _ => by decide,fun _ => bc.symm⟩
      | exact ⟨fun _ => by decide,fun _ => cd⟩
      | exact ⟨fun _ => by decide,fun _ => cd.symm⟩
      | exact ⟨fun _ => by decide,fun _ => ad⟩
      | exact ⟨fun _ => by decide,fun _ => ad.symm⟩
      | exact ⟨fun edge => False.elim (ac edge),fun edge => False.elim (by revert edge; decide)⟩
      | exact ⟨fun edge => False.elim (ac edge.symm),
          fun edge => False.elim (by revert edge; decide)⟩
      | exact ⟨fun edge => False.elim (bd edge),fun edge => False.elim (by revert edge; decide)⟩
      | exact ⟨fun edge => False.elim (bd edge.symm),
          fun edge => False.elim (by revert edge; decide)⟩
      | exact ⟨fun edge => False.elim (edge.ne rfl),fun edge => False.elim (by revert edge; decide)⟩

theorem supplied : ∃ side : OrbitFace N.rotation.toRotationSystem → Prop,
    let p := InducedFourCycleShores.walk (cycle N shared positive proper)
    let left := CycleFaceShores.left N.rotation p side
    let right := CycleFaceShores.right N.rotation p side
    (G.induce (left : Set V)).Connected ∧ (G.induce (right : Set V)).Connected ∧
      left.card < Fintype.card V ∧ right.card < Fintype.card V ∧
      left ∩ right = {N.d.fst,first N,extra N,second N} ∧
      left ∪ right = Finset.univ ∧
      (∀ u v, u ∈ left → u ∉ right → v ∈ right → v ∉ left → ¬ G.Adj u v) := by
  let C := cycle N shared positive proper
  have low : ∀ v, 3 ≤ G.degree v := by
    intro v
    by_cases atCore : v = N.d.fst
    · rw [atCore,N.arity]
      decide
    · rcases N.profile v atCore with five | six <;> omega
  obtain ⟨side,_width,separates,inside,outside⟩ := NativeSphericalCycleCut.exists_cut
    N.rotation N.sphere low (InducedFourCycleShores.walk C)
      (InducedFourCycleShores.walk_cycle C)
  have connections := InducedFourCycleShores.connected N.rotation N.sphere C side separates
  have strict := InducedFourCycleShores.proper N.rotation N.sphere C side separates inside outside
  refine ⟨side,connections.1,connections.2,strict.1,strict.2,?_,
    CycleFaceShores.cover N.rotation N.sphere _ side,?_⟩
  · rw [CycleFaceShores.intersection N.rotation N.sphere _ side separates,
      InducedFourCycleShores.rim]
    ext v
    simp only [InducedFourCycleShores.vertices,Finset.mem_image,Finset.mem_univ,true_and,
      Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp [C,cycle,point]
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
      · exact ⟨3,rfl⟩
  · intro u v ul ur vr vl
    exact CycleFaceShores.no_cross N.rotation N.sphere _ side separates ul ur vr vl

end
end FourColor.TwoTipRepeatedExtraShores
