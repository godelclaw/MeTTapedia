import MettapediaFourColor.NativeThreeStarGeometry
import MettapediaFourColor.FourFoldFourColouring

/-!
# Complete-colouring reconstruction across a native three-star

The smaller map has precisely the induced graph away from the hub.
Its whole colouring gives the three actual neighbour colours. A fourth
colour restores the hub, keeping every retained vertex value unchanged.
-/
namespace FourColor.NativeThreeStar

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (d : R.D) (geometry : Geometry R)
  (three : degree R (R.vertOf d) = 3)

local notation "S" => reduced R d geometry three

theorem reconstruct (colour : (rotationPrimalGraph S).Coloring (Fin 4)) :
    ∃ full : (rotationPrimalGraph R).Coloring (Fin 4),
      ∀ v : EulerianDartDeletion.Vertex R (keep R d), full v.val = colour v := by
  let value (v : V) : Fin 4 := if h : v = R.vertOf d then 0
    else colour ⟨v,(retained_vertex_iff R d geometry three v).mpr h⟩
  have proper {u v : V} (hu : u ≠ R.vertOf d) (hv : v ≠ R.vertOf d)
      (edge : (rotationPrimalGraph R).Adj u v) : value u ≠ value v := by
    simp only [value,dite_eq_right hu,dite_eq_right hv]
    exact colour.valid ((induced_adjacency R d geometry three _ _).mpr edge)
  obtain ⟨fresh,h0,h1,h2⟩ := FourFoldFourColouring.unused
    (value (neighbour R d 0)) (value (neighbour R d 1)) (value (neighbour R d 2))
  have unused (v : V) (edge : (rotationPrimalGraph R).Adj (R.vertOf d) v) :
      fresh ≠ value v := by
    obtain ⟨x,source,target⟩ := edge
    obtain ⟨i,same⟩ := hub_dart R d geometry three x source
    have vertex : v = neighbour R d i :=
      target.symm.trans (congrArg (fun x => R.vertOf (R.alpha x)) same.symm)
    rw [vertex]
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  let full : (rotationPrimalGraph R).Coloring (Fin 4) := .mk
    (fun v => if v = R.vertOf d then fresh else value v) (by
      intro u v edge
      by_cases hu : u = R.vertOf d
      · subst u
        simpa [edge.ne.symm] using unused v edge
      · by_cases hv : v = R.vertOf d
        · subst v
          simpa [hu] using (unused u edge.symm).symm
        · simpa [hu,hv] using proper hu hv edge)
  refine ⟨full,fun v => ?_⟩
  have away := (retained_vertex_iff R d geometry three v.val).mp v.property
  change (if v.val = R.vertOf d then fresh else value v.val) = colour v
  simp only [ite_eq_right away,value,dite_eq_right away]

theorem reduction :
    Geometry S ∧ Fintype.card (S).D + 6 = Fintype.card R.D ∧
      (∀ colour : (rotationPrimalGraph S).Coloring (Fin 4),
        ∃ full : (rotationPrimalGraph R).Coloring (Fin 4),
          ∀ v : EulerianDartDeletion.Vertex R (keep R d), full v.val = colour v) :=
  ⟨sphere_reduced R d geometry three,dart_count R d geometry three,
    reconstruct R d geometry three⟩

end
end FourColor.NativeThreeStar
