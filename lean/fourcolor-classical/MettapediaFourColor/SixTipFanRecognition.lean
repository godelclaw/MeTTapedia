import MettapediaFourColor.SingleSixOuterDisk
import MettapediaFourColor.ClosedElevenFanModel

/-!
# Actual ports of the eleven-fan with a six-valent retained tip

The exterior retains the tip and every original vertex outside the hub
and ten active petals. Its twelve ports are injective; all six hats are
independent. The complete retained tip star has the two end hats and
the extra tip neighbour. No exterior colouring is assumed.
-/
namespace FourColor.SixTipFanRecognition

open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalOverlap ClosedPairedFanConstant
open SingleSixRimStars (A boundary extra)
open ClosedElevenFanRecognition (Exterior keep)

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (d : G.Dart) (cyclic : rotation.IsVertexwiseCyclic)
  (arity : G.degree d.fst = 11) (tri : Triangular rotation)
  (five : ∀ i : Fin 11, i ≠ 0 → G.degree (PuncturedStarReturns.rim rotation d i) = 5)
  (six : G.degree (PuncturedStarReturns.rim rotation d (n := 6) 0) = 6)
  (sphere : SphericalSixStarSupply.Sphere G rotation) (low : ∀ v, 5 ≤ G.degree v)
  (degrees : ∀ v, v ≠ d.fst → G.degree v = 5 ∨ G.degree v = 6)

local notation "B" => boundary rotation d cyclic arity tri
local notation "X" => extra rotation d cyclic arity tri

include five six sphere low in
theorem outer_kept (i : Fin 11) : B i ∈ keep rotation d :=
  ⟨SingleSixRimStars.boundary_ne_hub rotation d cyclic arity tri five six i,
    fun j => SingleSixRimStars.boundary_ne_rim rotation d cyclic arity tri five six sphere low
      i ⟨j.val + 1,by omega⟩⟩

include five six sphere low in
theorem extra_kept : X ∈ keep rotation d :=
  ⟨SingleSixRimStars.extra_ne_hub rotation d cyclic arity tri six,
    fun j => SingleSixRimStars.extra_ne_rim rotation d cyclic arity tri five six sphere low
      ⟨j.val + 1,by omega⟩⟩

def port : Fin 12 → Exterior rotation d :=
  Fin.cases ⟨A rotation d (n := 6) 0,ClosedElevenFanRecognition.tip_kept rotation d cyclic arity⟩
    (fun i => ⟨B i,outer_kept rotation d cyclic arity tri five six sphere low i⟩)

def extraVertex : Exterior rotation d :=
  ⟨X,extra_kept rotation d cyclic arity tri five six sphere low⟩

abbrev graph := G.induce (keep rotation d)

theorem tip_value : (port rotation d cyclic arity tri five six sphere low (tip (m := 5))).val =
    A rotation d (n := 6) 0 := rfl

theorem hat_value (i : Fin 6) :
    (port rotation d cyclic arity tri five six sphere low (hat (m := 5) i)).val =
      B ⟨2 * i.val,by omega⟩ := by
  have same : hat (m := 5) i = (⟨2 * i.val,by omega⟩ : Fin 11).succ := Fin.ext rfl
  rw [same]
  rfl

theorem free_value (i : Fin 5) :
    (port rotation d cyclic arity tri five six sphere low (free (m := 5) i)).val =
      B ⟨2 * i.val + 1,by omega⟩ := by
  have same : free (m := 5) i = (⟨2 * i.val + 1,by omega⟩ : Fin 11).succ := Fin.ext rfl
  rw [same]
  rfl

include degrees in
theorem injective : Function.Injective (port rotation d cyclic arity tri five six sphere low) := by
  intro i j
  refine Fin.cases ?_ (fun a => ?_) i
  · refine Fin.cases ?_ (fun c => ?_) j
    · intro _; rfl
    · intro same
      exact (SingleSixRimStars.boundary_ne_rim rotation d cyclic arity tri five six sphere low
        c 0 (congrArg Subtype.val same).symm).elim
  · refine Fin.cases ?_ (fun c => ?_) j
    · intro same
      exact (SingleSixRimStars.boundary_ne_rim rotation d cyclic arity tri five six sphere low
        a 0 (congrArg Subtype.val same)).elim
    · intro same
      exact congrArg Fin.succ (SingleSixOuterRow.boundary_injective rotation d cyclic arity tri
        five six sphere low degrees (congrArg Subtype.val same))

include degrees in
theorem independent (i j : Fin 6) :
    ¬ (graph (G := G) rotation d).Adj
      (port rotation d cyclic arity tri five six sphere low (hat (m := 5) i))
      (port rotation d cyclic arity tri five six sphere low (hat (m := 5) j)) := by
  intro edge
  change G.Adj
    (port rotation d cyclic arity tri five six sphere low (hat (m := 5) i)).val
    (port rotation d cyclic arity tri five six sphere low (hat (m := 5) j)).val at edge
  rw [hat_value,hat_value] at edge
  exact SingleSixOuterDisk.independent_hats rotation d cyclic arity tri five six sphere low
    degrees i j edge

theorem extra_edge : (graph (G := G) rotation d).Adj
    (port rotation d cyclic arity tri five six sphere low (tip (m := 5)))
    (extraVertex rotation d cyclic arity tri five six sphere low) := by
  change G.Adj (A rotation d (n := 6) 0) X
  have edge := (SingleSixRimStars.turn rotation d cyclic arity tri 0 4).adj
  rwa [FiveRimAnnulus.source] at edge

theorem tip_star (v : Exterior rotation d)
    (edge : (graph (G := G) rotation d).Adj
      (port rotation d cyclic arity tri five six sphere low (tip (m := 5))) v) :
    v = port rotation d cyclic arity tri five six sphere low (hat (m := 5) 0) ∨
      v = port rotation d cyclic arity tri five six sphere low (hat (m := 5) 5) ∨
      v = extraVertex rotation d cyclic arity tri five six sphere low := by
  change G.Adj (A rotation d (n := 6) 0) v.val at edge
  rcases SingleSixRimStars.neighbours_six rotation d cyclic arity tri five six v.val edge with
    next | hub | previous | left | middle | right
  · exact (v.property.2 0 next).elim
  · exact (v.property.1 hub).elim
  · exact (v.property.2 9 previous).elim
  · exact Or.inr (Or.inl (Subtype.ext (by rw [hat_value]; exact left)))
  · exact Or.inr (Or.inr (Subtype.ext middle))
  · exact Or.inl (Subtype.ext (by rw [hat_value]; exact right))

end
end FourColor.SixTipFanRecognition
