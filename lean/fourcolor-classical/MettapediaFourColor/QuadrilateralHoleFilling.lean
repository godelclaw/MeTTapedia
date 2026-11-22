import MettapediaFourColor.TriangularFlipRim
import MettapediaFourColor.NativeThreeStarDegrees

/-!
# A structural diagonal filling of an actual quadrilateral hole

Flip one spoke of a four-valent simple star, then delete the resulting
three-valent apex. The output is a spherical native map with six fewer
actual darts. Its retained graph is exactly the old graph away from the
apex with the named diagonal added. Complete colourings retain all shore
values. This fills an artificial cap apex; it does not restore an arbitrary
four-valent source vertex or supply a cap cut from every source.
-/
namespace FourColor.QuadrilateralHoleFilling

open SimpleGraph Mettapedia.GraphTheory.FourColor EulerianSphere TriangularFlip
open GoertzelV24FaceDualConnectedness

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (d : R.D) (geometry : Geometry R)
  (four : degree R (R.vertOf d) = 4) (simple : SimpleAt R (R.vertOf d))

include geometry four simple in
theorem distinct : Function.Injective (corner R d) :=
  supplied_corners R d geometry simple (by omega)

abbrev peeled := flipped R d geometry (distinct R d geometry four simple)
def root : (peeled R d geometry four simple).D := chart R d 4

theorem root_at : (peeled R d geometry four simple).vertOf (root R d geometry four simple) =
    R.vertOf d := by
  have source := flip_label_away R d geometry (distinct R d geometry four simple) (chart R d 4)
    (fun same => (by decide : (4 : Fin 6) ≠ 0)
      (chart_injective R d geometry (distinct R d geometry four simple) same))
    (fun same => (by decide : (4 : Fin 6) ≠ 3)
      (chart_injective R d geometry (distinct R d geometry four simple) same))
  exact source.trans (chart_source R d 4)

theorem three : degree (peeled R d geometry four simple)
    ((peeled R d geometry four simple).vertOf (root R d geometry four simple)) = 3 := by
  rw [root_at]
  have count := flipped_hub_degree R d geometry (distinct R d geometry four simple)
  change degree (peeled R d geometry four simple) (R.vertOf d) + 1 = _ at count
  omega

theorem peeledSphere : Geometry (peeled R d geometry four simple) :=
  flipped_spherical R d geometry (distinct R d geometry four simple)

abbrev Vertex := EulerianDartDeletion.Vertex (peeled R d geometry four simple)
  (NativeThreeStar.keep (peeled R d geometry four simple) (root R d geometry four simple))

abbrev filled := NativeThreeStar.reduced (peeled R d geometry four simple)
  (root R d geometry four simple) (peeledSphere R d geometry four simple)
    (three R d geometry four simple)

def project (v : V) : Vertex R d geometry four simple :=
  NativeThreeStar.project (peeled R d geometry four simple) (root R d geometry four simple)
    (peeledSphere R d geometry four simple) (three R d geometry four simple) v

theorem retained (v : Vertex R d geometry four simple) : v.val ≠ R.vertOf d := by
  have away := (NativeThreeStar.retained_vertex_iff (peeled R d geometry four simple)
    (root R d geometry four simple) (peeledSphere R d geometry four simple)
      (three R d geometry four simple) v.val).mp v.property
  rwa [root_at] at away

theorem project_value (v : V) (away : v ≠ R.vertOf d) :
    (project R d geometry four simple v).val = v := by
  apply NativeThreeStar.project_value
  rwa [root_at]

theorem sphere : Geometry (filled R d geometry four simple) :=
  NativeThreeStar.sphere_reduced (peeled R d geometry four simple) (root R d geometry four simple)
    (peeledSphere R d geometry four simple) (three R d geometry four simple)

theorem dart_count : Fintype.card (filled R d geometry four simple).D + 6 =
    Fintype.card R.D :=
  NativeThreeStar.dart_count (peeled R d geometry four simple) (root R d geometry four simple)
    (peeledSphere R d geometry four simple) (three R d geometry four simple)

theorem strict_darts : Nat.card (filled R d geometry four simple).D < Nat.card R.D := by
  have count := dart_count R d geometry four simple
  simp only [Nat.card_eq_fintype_card]
  omega

theorem peeled_adjacency {u v : V} (awayU : u ≠ R.vertOf d) (awayV : v ≠ R.vertOf d) :
    (rotationPrimalGraph (peeled R d geometry four simple)).Adj u v ↔
      (rotationPrimalGraph R).Adj u v ∨
      (u = corner R d 2 ∧ v = corner R d 3) ∨
      (u = corner R d 3 ∧ v = corner R d 2) := by
  constructor
  · rintro ⟨x,source,target⟩
    by_cases forward : x = d
    · subst x
      right; left
      change flipLabel R d d = u at source
      change flipLabel R d (R.alpha d) = v at target
      rw [flipLabel_eq R d geometry (distinct R d geometry four simple)] at source target
      simpa only [ite_true,R.alpha_fixfree,ite_false] using And.intro source.symm target.symm
    · by_cases backward : x = R.alpha d
      · subst x
        right; right
        change flipLabel R d (R.alpha d) = u at source
        change flipLabel R d (R.alpha (R.alpha d)) = v at target
        rw [R.alpha_involutive] at target
        rw [flipLabel_eq R d geometry (distinct R d geometry four simple)] at source target
        simpa only [ite_true,R.alpha_fixfree,ite_false] using And.intro source.symm target.symm
      · left
        have reverseForward : R.alpha x ≠ d := by
          intro same
          apply backward
          simpa only [R.alpha_involutive] using congrArg R.alpha same
        have reverseBackward : R.alpha x ≠ R.alpha d := fun same => forward (R.alpha.injective same)
        change flipLabel R d x = u at source
        change flipLabel R d (R.alpha x) = v at target
        rw [flip_label_away R d geometry (distinct R d geometry four simple) _ forward backward]
          at source
        rw [flip_label_away R d geometry (distinct R d geometry four simple) _
          reverseForward reverseBackward] at target
        exact ⟨x,source,target⟩
  · rintro (edge | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · obtain ⟨x,source,target⟩ := edge
      have forward : x ≠ d := fun same => awayU (source.symm.trans (congrArg R.vertOf same))
      have backward : x ≠ R.alpha d := by
        intro same
        apply awayV
        have value := congrArg (fun z => R.vertOf (R.alpha z)) same
        rw [R.alpha_involutive] at value
        exact target.symm.trans value
      simpa only [source,target] using
        retained_edge R d geometry (distinct R d geometry four simple) x forward backward
    · refine ⟨d,?_,?_⟩
      · change flipLabel R d d = corner R d 2
        rw [flipLabel_eq R d geometry (distinct R d geometry four simple),ite_eq_left rfl]
      · change flipLabel R d (R.alpha d) = corner R d 3
        rw [flipLabel_eq R d geometry (distinct R d geometry four simple),
          ite_eq_right (R.alpha_fixfree d),ite_eq_left rfl]
    · refine ⟨R.alpha d,?_,?_⟩
      · change flipLabel R d (R.alpha d) = corner R d 3
        rw [flipLabel_eq R d geometry (distinct R d geometry four simple),
          ite_eq_right (R.alpha_fixfree d),ite_eq_left rfl]
      · change flipLabel R d (R.alpha (R.alpha d)) = corner R d 2
        rw [R.alpha_involutive,flipLabel_eq R d geometry (distinct R d geometry four simple),
          ite_eq_left rfl]

theorem adjacency (u v : Vertex R d geometry four simple) :
    (rotationPrimalGraph (filled R d geometry four simple)).Adj u v ↔
      (rotationPrimalGraph R).Adj u.val v.val ∨
      (u.val = corner R d 2 ∧ v.val = corner R d 3) ∨
      (u.val = corner R d 3 ∧ v.val = corner R d 2) :=
  (NativeThreeStar.induced_adjacency (peeled R d geometry four simple)
    (root R d geometry four simple) (peeledSphere R d geometry four simple)
    (three R d geometry four simple) u v).trans
      (peeled_adjacency R d geometry four simple (retained R d geometry four simple u)
        (retained R d geometry four simple v))

theorem diagonal : (rotationPrimalGraph (filled R d geometry four simple)).Adj
    (project R d geometry four simple (corner R d 2))
    (project R d geometry four simple (corner R d 3)) := by
  have away (i : Fin 4) (nonzero : i ≠ 0) : corner R d i ≠ R.vertOf d := by
    intro same
    exact nonzero (distinct R d geometry four simple same)
  apply (adjacency R d geometry four simple _ _).mpr
  rw [project_value R d geometry four simple _ (away 2 (by decide)),
    project_value R d geometry four simple _ (away 3 (by decide))]
  exact Or.inr (Or.inl ⟨rfl,rfl⟩)

theorem degree_balance (v : Vertex R d geometry four simple) :
    degree (filled R d geometry four simple) v +
      (if (rotationPrimalGraph (peeled R d geometry four simple)).Adj (R.vertOf d) v.val
        then 1 else 0) + (if corner R d 1 = v.val then 1 else 0) =
    degree R v.val + (if corner R d 2 = v.val then 1 else 0) +
      (if corner R d 3 = v.val then 1 else 0) := by
  have after := NativeThreeStar.degree_loss (peeled R d geometry four simple)
    (root R d geometry four simple) (peeledSphere R d geometry four simple)
    (three R d geometry four simple) v
  have after' : degree (filled R d geometry four simple) v +
      (if (rotationPrimalGraph (peeled R d geometry four simple)).Adj (R.vertOf d) v.val
        then 1 else 0) = degree (peeled R d geometry four simple) v.val := by
    simpa only [root_at] using after
  have before := TriangularFlip.degree_balance R d geometry
    (distinct R d geometry four simple) v.val
  have away : corner R d 0 ≠ v.val := (retained R d geometry four simple v).symm
  simp only [ite_eq_right away,Nat.add_zero] at before
  calc
    _ = degree (peeled R d geometry four simple) v.val +
        (if corner R d 1 = v.val then 1 else 0) := congrArg
      (fun n => n + (if corner R d 1 = v.val then 1 else 0)) after'
    _ = _ := before

def retainedColouring {C : Type*}
    (colour : (rotationPrimalGraph (filled R d geometry four simple)).Coloring C) :
    ((rotationPrimalGraph R).induce {v | v ≠ R.vertOf d}).Coloring C := by
  refine .mk (fun v => colour (project R d geometry four simple v.val)) ?_
  intro u v edge
  apply colour.valid
  apply (adjacency R d geometry four simple _ _).mpr
  left
  rwa [project_value R d geometry four simple u.val u.property,
    project_value R d geometry four simple v.val v.property]

end
end FourColor.QuadrilateralHoleFilling
