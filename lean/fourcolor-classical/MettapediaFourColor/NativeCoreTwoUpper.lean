import MettapediaFourColor.NativeCoreTwoStar

/-!
# A six-degree bound supplies a successor to degree-two deletion

Every surviving native degree weakly decreases. The other rim neighbour
loses two distinct incidences and remains adjacent to the core. Thus the
upper bound six supplies another low fringe without a remote-five bound.
-/
namespace FourColor.NativeCoreTwoUpper

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere EulerianTwoStar EulerianDartGeometry

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (d : R.D) (geometry : Geometry R)
  (two : EulerianSphere.degree R ((R).vertOf d) = 2) (nonbase : 3 < Fintype.card V)

local notation "S" => EulerianTwoStar.reduced R d geometry two nonbase
local notation "c" => R.vertOf (R.alpha d)
local notation "b" => R.vertOf (R.alpha (R.rho d))
local notation "C" => projectVertex R d geometry two nonbase c

theorem original_away (v : EulerianDartDeletion.Vertex R (EulerianTwoStar.keep R d))
    (away : v ≠ C) : v.val ≠ c := by
  intro same
  apply away
  exact Subtype.ext (same.trans (NativeCoreTwoStar.core_value R d geometry two nonbase).symm)

theorem upper (old : ∀ v, v ≠ c → EulerianSphere.degree R v ≤ 6) :
    ∀ v, v ≠ C → EulerianSphere.degree S v ≤ 6 := by
  intro v away
  have bound := old v.val (original_away R d geometry two nonbase v away)
  have balance := EulerianTwoStar.degree_balance R d geometry two nonbase v
  omega

theorem supplied_low (old : ∀ v, v ≠ c → EulerianSphere.degree R v ≤ 6) :
    ∃ v, (rotationPrimalGraph S).Adj C v ∧ EulerianSphere.degree S v ≤ 4 := by
  let v := projectVertex R d geometry two nonbase b
  have awayHub : b ≠ (R).vertOf d := by
    simpa only [(R).vert_rho] using ((R).no_self_loops ((R).rho d)).symm
  have source : v.val = b := project_value R d geometry two nonbase b awayHub
  have away : v ≠ C := by
    intro same
    have equal := congrArg Subtype.val same
    rw [source,NativeCoreTwoStar.core_value] at equal
    exact (two_rim_distinct_vertices R geometry d two).symm equal
  let first := (R).alpha ((R).rho d)
  let second := (R).alpha ((R).rho ((R).alpha d))
  have distinct : first ≠ second := by
    intro same
    exact (R).alpha_fixfree d ((R).rho.injective ((R).alpha.injective same)).symm
  have srcFirst : (R).vertOf first = v.val := source.symm
  have srcSecond : (R).vertOf second = v.val :=
    (outer_edge_target R d geometry two).trans source.symm
  have sub : ({first,second} : Finset R.D) ⊆
      (EulerianTwoStar.removed R d).filter (fun x => (R).vertOf x = v.val) := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨by simp [EulerianTwoStar.removed,first],srcFirst⟩
    · exact Finset.mem_filter.mpr ⟨by simp [EulerianTwoStar.removed,second],srcSecond⟩
  have loss : 2 ≤ ((EulerianTwoStar.removed R d).filter
      (fun x => (R).vertOf x = v.val)).card := by
    have bound := Finset.card_le_card sub
    rwa [Finset.card_pair distinct] at bound
  have balance := EulerianTwoStar.degree_balance R d geometry two nonbase v
  have bound := old v.val (original_away R d geometry two nonbase v away)
  refine ⟨v,?_,by omega⟩
  apply (induced_adjacency R d geometry two nonbase C v).mpr
  rw [NativeCoreTwoStar.core_value,source]
  exact ⟨(R).rho ((R).alpha d),(R).vert_rho _,outer_edge_target R d geometry two⟩

end
end FourColor.NativeCoreTwoUpper
