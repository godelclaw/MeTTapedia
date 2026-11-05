import MettapediaFourColor.TriangularFlipEar

/-!
# Independent vertex stars survive an ear flip

Flipping a spoke changes only the hub and its three neighbouring corners.
A vertex outside the closed hub neighbourhood keeps its darts, targets,
degree and simplicity. The hub loses one neighbour and acquires none.
-/

namespace FourColor.TriangularFlip
open Mettapedia.GraphTheory.FourColor EulerianSphere
open GoertzelV24FaceDualConnectedness
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (d : R.D) (geometry : Geometry R)
  (distinct : Function.Injective (corner R d))
  (v : V) (different : v ≠ R.vertOf d)
  (separate : ¬ (rotationPrimalGraph R).Adj (R.vertOf d) v)

include geometry distinct different separate

theorem outside_corners (i : Fin 4) : corner R d i ≠ v := by
  have edge (i : Fin 6) :
      (rotationPrimalGraph R).Adj (corner R d (sourceIndex i)) (corner R d (targetIndex i)) :=
    ⟨chart R d i,chart_source R d i,chart_target R d geometry i⟩
  fin_cases i
  · exact different.symm
  · intro same; exact separate (same ▸ edge 0)
  · intro same; exact separate (same ▸ (edge 2).symm)
  · intro same; exact separate (same ▸ edge 4)

theorem outside_fibre (x : R.D) : flipLabel R d x = v ↔ R.vertOf x = v := by
  rw [flipLabel_eq R d geometry distinct]
  by_cases hd : x = d
  · subst x
    simp only [ite_true]
    exact iff_of_false (outside_corners R d geometry distinct v different separate 2) different.symm
  · by_cases he : x = R.alpha d
    · subst x
      simp only [hd,ite_false,ite_true]
      exact iff_of_false (outside_corners R d geometry distinct v different separate 3)
        (outside_corners R d geometry distinct v different separate 1)
    · simp only [hd,he,ite_false]

theorem outside_target (x : R.D) (source : R.vertOf x = v) :
    flipLabel R d (R.alpha x) = R.vertOf (R.alpha x) := by
  apply flip_label_away R d geometry distinct
  · intro same
    have h : x = R.alpha d := by simpa only [R.alpha_involutive] using congrArg R.alpha same
    exact outside_corners R d geometry distinct v different separate 1
      ((congrArg R.vertOf h).symm.trans source)
  · intro same
    have h := R.alpha.injective same
    exact different (source.symm.trans (congrArg R.vertOf h))

theorem outside_degree : degree (flipped R d geometry distinct) v = degree R v := by
  unfold degree RotationSystem.dartsAt
  congr 1
  ext x
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  exact outside_fibre R d geometry distinct v different separate x

theorem outside_simple (simple : SimpleAt R v) : SimpleAt (flipped R d geometry distinct) v := by
  intro x y hx hy same
  change R.D at x y
  have ox := (outside_fibre R d geometry distinct v different separate x).mp hx
  have oy := (outside_fibre R d geometry distinct v different separate y).mp hy
  change flipLabel R d (R.alpha x) = flipLabel R d (R.alpha y) at same
  rw [outside_target R d geometry distinct v different separate x ox,
    outside_target R d geometry distinct v different separate y oy] at same
  exact simple x y ox oy same

theorem outside_adjacent (w : V) :
    (rotationPrimalGraph (flipped R d geometry distinct)).Adj v w ↔
      (rotationPrimalGraph R).Adj v w := by
  constructor
  · rintro ⟨x,source,target⟩
    change R.D at x
    have old := (outside_fibre R d geometry distinct v different separate x).mp source
    change flipLabel R d (R.alpha x) = w at target
    rw [outside_target R d geometry distinct v different separate x old] at target
    exact ⟨x,old,target⟩
  · rintro ⟨x,source,target⟩
    refine ⟨x,(outside_fibre R d geometry distinct v different separate x).mpr source,?_⟩
    change flipLabel R d (R.alpha x) = w
    rw [outside_target R d geometry distinct v different separate x source,target]

omit v different separate in
theorem hub_edge_reflected (w : V)
    (edge : (rotationPrimalGraph (flipped R d geometry distinct)).Adj (R.vertOf d) w) :
    (rotationPrimalGraph R).Adj (R.vertOf d) w := by
  obtain ⟨x,source,target⟩ := edge
  change R.D at x
  obtain ⟨old,xd⟩ := (flipped_hub_fibre R d geometry distinct x).mp source
  have axd : R.alpha x ≠ d := by
    intro same
    have h : x = R.alpha d := by simpa only [R.alpha_involutive] using congrArg R.alpha same
    exact R.no_self_loops d (old.symm.trans (congrArg R.vertOf h))
  have axe : R.alpha x ≠ R.alpha d := fun h => xd (R.alpha.injective h)
  change flipLabel R d (R.alpha x) = w at target
  rw [flip_label_away R d geometry distinct _ axd axe] at target
  exact ⟨x,old,target⟩

end
end FourColor.TriangularFlip
