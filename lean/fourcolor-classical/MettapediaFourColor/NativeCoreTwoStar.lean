import MettapediaFourColor.EulerianTwoStarReduction
import MettapediaFourColor.FourFoldFourColouring
import MettapediaFourColor.NativeCoreCurvature

/-!
# A degree-two fringe deletion preserves the actual core budget

The removed incidences lie at the deleted vertex, the core and their common
rim neighbour. Every remote output vertex keeps its complete native degree.
Reconstruction uses every smaller four-colouring and preserves every retained
vertex colour. The operation removes six actual darts.
-/
namespace FourColor.NativeCoreTwoStar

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

theorem core_value : (C).val = c :=
  project_value R d geometry two nonbase c ((R).no_self_loops d).symm

theorem remote_origin (v : EulerianDartDeletion.Vertex R (EulerianTwoStar.keep R d))
    (away : v ≠ C) (remote : ¬ (rotationPrimalGraph S).Adj C v) :
    v.val ≠ c ∧ ¬ (rotationPrimalGraph R).Adj c v.val := by
  constructor
  · intro same
    exact away (Subtype.ext (same.trans (core_value R d geometry two nonbase).symm))
  · intro edge
    apply remote
    apply (induced_adjacency R d geometry two nonbase C v).mpr
    simpa only [core_value R d geometry two nonbase] using edge

theorem remote_degree (v : EulerianDartDeletion.Vertex R (EulerianTwoStar.keep R d))
    (away : v ≠ C) (remote : ¬ (rotationPrimalGraph S).Adj C v) :
    EulerianSphere.degree S v = EulerianSphere.degree R v.val := by
  have notHub := (retained_vertex_iff R d geometry two nonbase v.val).mp v.property
  have notFirst := (remote_origin R d geometry two nonbase v away remote).1
  have notSecond : v.val ≠ b := by
    intro same
    apply remote
    apply (induced_adjacency R d geometry two nonbase C v).mpr
    rw [core_value R d geometry two nonbase,same]
    exact ⟨(R).rho ((R).alpha d),(R).vert_rho _,outer_edge_target R d geometry two⟩
  have erased : ((EulerianTwoStar.removed R d).filter fun x => (R).vertOf x = v.val).card = 0 := by
    simp [EulerianTwoStar.removed,Finset.filter_insert,Finset.filter_singleton,
      (R).vert_rho,outer_edge_target R d geometry two,
      notHub.symm,notFirst.symm,notSecond.symm]
  have balance := degree_balance R d geometry two nonbase v
  rw [erased,Nat.add_zero] at balance
  exact balance

theorem remote_minimum
    (lower : ∀ u, u ≠ c → ¬ (rotationPrimalGraph R).Adj c u →
      5 ≤ EulerianSphere.degree R u) :
    ∀ v, v ≠ C → ¬ (rotationPrimalGraph S).Adj C v →
      5 ≤ EulerianSphere.degree S v := by
  intro v away remote
  obtain ⟨different,notAdjacent⟩ := remote_origin R d geometry two nonbase v away remote
  rw [remote_degree R d geometry two nonbase v away remote]
  exact lower v.val different notAdjacent

theorem remote_fives : (NativeCoreCurvature.remoteFive S C).card ≤
    (NativeCoreCurvature.remoteFive R c).card := by
  apply Finset.card_le_card_of_injOn Subtype.val
  · intro v member
    obtain ⟨away,remote,five⟩ := (Finset.mem_filter.mp member).2
    obtain ⟨different,notAdjacent⟩ := remote_origin R d geometry two nonbase v away remote
    have count := remote_degree R d geometry two nonbase v away remote
    rw [five] at count
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,different,notAdjacent,count.symm⟩
  · intro left _ right _ same
    exact Subtype.ext same

theorem reconstruct
    (colour : (rotationPrimalGraph S).Coloring (Fin 4)) :
    ∃ full : (rotationPrimalGraph R).Coloring (Fin 4),
      ∀ v : EulerianDartDeletion.Vertex R (EulerianTwoStar.keep R d),
        full v.val = colour v := by
  let value (v : V) : Fin 4 := if h : v = (R).vertOf d then 0
    else colour ⟨v,(retained_vertex_iff R d geometry two nonbase v).mpr h⟩
  have proper {u v : V} (hu : u ≠ (R).vertOf d) (hv : v ≠ (R).vertOf d)
      (edge : (rotationPrimalGraph R).Adj u v) : value u ≠ value v := by
    simp only [value,dite_eq_right hu,dite_eq_right hv]
    exact colour.valid ((induced_adjacency R d geometry two nonbase _ _).mpr edge)
  obtain ⟨fresh,first,second,_⟩ := FourFoldFourColouring.unused (value c) (value b) (value c)
  have unused (v : V) (edge : (rotationPrimalGraph R).Adj ((R).vertOf d) v) : fresh ≠ value v := by
    obtain ⟨x,source,target⟩ := edge
    have member : x ∈ (R).dartsAt ((R).vertOf d) := by simp [RotationSystem.dartsAt,source]
    rw [two_star R geometry d two] at member
    rcases Finset.mem_insert.mp member with equal | member
    · have same := target.symm.trans (congrArg (fun x => (R).vertOf ((R).alpha x)) equal)
      simpa only [same] using first
    · have equal := Finset.mem_singleton.mp member
      have same := target.symm.trans (congrArg (fun x => (R).vertOf ((R).alpha x)) equal)
      simpa only [same] using second
  let full : (rotationPrimalGraph R).Coloring (Fin 4) := .mk
    (fun v => if v = (R).vertOf d then fresh else value v) (by
      intro u v edge
      by_cases hu : u = (R).vertOf d
      · subst u
        simpa [edge.ne.symm] using unused v edge
      · by_cases hv : v = (R).vertOf d
        · subst v
          simpa [hu] using (unused u edge.symm).symm
        · simpa [hu,hv] using proper hu hv edge)
  refine ⟨full,fun v => ?_⟩
  have away := (retained_vertex_iff R d geometry two nonbase v.val).mp v.property
  change (if v.val = (R).vertOf d then fresh else value v.val) = colour v
  simp only [ite_eq_right away,value,dite_eq_right away]

theorem preserves_and_supplies
    (lower : ∀ u, u ≠ c → ¬ (rotationPrimalGraph R).Adj c u →
      5 ≤ EulerianSphere.degree R u)
    (few : (NativeCoreCurvature.remoteFive R c).card ≤ 5) :
    Geometry S ∧
    Fintype.card (S).D + 6 = Fintype.card R.D ∧
    (∀ v, v ≠ C → ¬ (rotationPrimalGraph S).Adj C v →
      5 ≤ EulerianSphere.degree S v) ∧
    (NativeCoreCurvature.remoteFive S C).card ≤ 5 ∧
    (∃ v, (rotationPrimalGraph S).Adj C v ∧ EulerianSphere.degree S v ≤ 4) ∧
    (∀ colour : (rotationPrimalGraph S).Coloring (Fin 4),
      ∃ full : (rotationPrimalGraph R).Coloring (Fin 4),
        ∀ v : EulerianDartDeletion.Vertex R (EulerianTwoStar.keep R d),
          full v.val = colour v) := by
  have sphere := sphere_reduced R d geometry two nonbase
  have lower' := remote_minimum R d geometry two nonbase lower
  have few' := (remote_fives R d geometry two nonbase).trans few
  exact ⟨sphere,dart_count_reduced R d geometry two nonbase,lower',few',
    NativeCoreCurvature.supplied_low S C sphere lower' few',
    reconstruct R d geometry two nonbase⟩

end
end FourColor.NativeCoreTwoStar
