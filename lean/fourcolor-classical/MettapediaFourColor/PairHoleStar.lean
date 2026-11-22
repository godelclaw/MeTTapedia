import MettapediaFourColor.TriangularFlipRim
import MettapediaFourColor.FourFoldFourColouring
import MettapediaFourColor.FanHoleSite

/-!
# A pentagonal hole with one shared opposite boundary pair

Flip one artificial hub spoke, then fold the resulting four-star. The
specified nonadjacent neighbours are identified in one actual spherical
output. Every edge away from the artificial hub is preserved, and a complete
output field pulls back with the required boundary equality. The operation
removes twelve darts; recursive degree admission remains separate.
-/
namespace FourColor.PairHoleStar

open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere TriangularFlip

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (d : R.D) (geometry : Geometry R)
  (five : degree R (R.vertOf d) = 5) (simple : SimpleAt R (R.vertOf d))

abbrev spoke (i : Fin 5) := FanHoleStar.spoke R d i
abbrev neighbour (i : Fin 5) := FanHoleStar.neighbour R d i

include geometry five simple in
theorem corners : Function.Injective (corner R d) :=
  supplied_corners R d geometry simple (by omega)

abbrev flipped := TriangularFlip.flipped R d geometry (corners R d geometry five simple)

theorem flip_sphere : Geometry (flipped R d geometry five simple) :=
  flipped_spherical R d geometry (corners R d geometry five simple)

include geometry five simple in
theorem boundary : Function.Injective (neighbour R d) :=
  fan_boundary R d geometry (Or.inl rfl) five simple

include geometry five in
theorem spoke_ne_zero (i : Fin 5) (away : i ≠ 0) : spoke R d i ≠ d := by
  intro same
  have first : spoke R d 0 = d := rfl
  exact away (FanHoleStar.spoke_injective R d geometry five (Or.inl rfl)
    (same.trans first.symm))

theorem spoke_ne_reverse (i : Fin 5) : spoke R d i ≠ R.alpha d := by
  intro same
  have atHub := congrArg R.vertOf same
  rw [FanHoleStar.spoke_source] at atHub
  exact R.no_self_loops d atHub

abbrev nextDart : (flipped R d geometry five simple).D := spoke R d 1

include geometry five simple in
theorem next_at : (flipped R d geometry five simple).vertOf
    (nextDart R d geometry five simple) = R.vertOf d := by
  change flipLabel R d (spoke R d 1) = R.vertOf d
  rw [flip_label_away R d geometry (corners R d geometry five simple)
    (spoke R d 1) (spoke_ne_zero R d geometry five 1 (by decide)) (spoke_ne_reverse R d 1),
    FanHoleStar.spoke_source]

include geometry five simple in
theorem four : degree (flipped R d geometry five simple)
    ((flipped R d geometry five simple).vertOf (nextDart R d geometry five simple)) = 4 := by
  rw [next_at]
  have count := flipped_hub_degree R d geometry (corners R d geometry five simple)
  change degree (flipped R d geometry five simple) (R.vertOf d) + 1 = degree R (R.vertOf d)
    at count
  omega

include geometry five simple in
theorem first_rotation : (flipped R d geometry five simple).rho (spoke R d 1) =
    spoke R d 2 := by
  rw [hub_rotation R d geometry (corners R d geometry five simple) (spoke R d 1)
    (FanHoleStar.spoke_source R d 1) (spoke_ne_zero R d geometry five 1 (by decide)),
    FanHoleStar.rotate R d geometry five (Or.inl rfl)]
  exact ite_eq_right (spoke_ne_zero R d geometry five 2 (by decide))

include geometry five simple in
theorem second_rotation : (flipped R d geometry five simple).rho (spoke R d 2) =
    spoke R d 3 := by
  rw [hub_rotation R d geometry (corners R d geometry five simple) (spoke R d 2)
    (FanHoleStar.spoke_source R d 2) (spoke_ne_zero R d geometry five 2 (by decide)),
    FanHoleStar.rotate R d geometry five (Or.inl rfl)]
  exact ite_eq_right (spoke_ne_zero R d geometry five 3 (by decide))

include geometry five simple in
theorem neighbour_zero : EulerianFourStar.neighbour (flipped R d geometry five simple)
    (nextDart R d geometry five simple) 0 = neighbour R d 1 := by
  exact hub_target R d geometry (corners R d geometry five simple) (spoke R d 1)
    (FanHoleStar.spoke_source R d 1) (spoke_ne_zero R d geometry five 1 (by decide))

include geometry five simple in
theorem neighbour_two : EulerianFourStar.neighbour (flipped R d geometry five simple)
    (nextDart R d geometry five simple) 2 = neighbour R d 3 := by
  have powers : ((flipped R d geometry five simple).rho ^ 2)
      (spoke R d 1) = spoke R d 3 := by
    rw [pow_two,Perm.mul_apply,first_rotation,second_rotation]
  change (flipped R d geometry five simple).vertOf
    ((flipped R d geometry five simple).alpha
      (((flipped R d geometry five simple).rho ^ 2) (spoke R d 1))) = neighbour R d 3
  rw [powers]
  exact hub_target R d geometry (corners R d geometry five simple) (spoke R d 3)
    (FanHoleStar.spoke_source R d 3) (spoke_ne_zero R d geometry five 3 (by decide))

include geometry five simple in
theorem third_away_corners (i : Fin 4) : corner R d i ≠ neighbour R d 3 := by
  have c1 : corner R d 1 = neighbour R d 0 := rfl
  have c3 : corner R d 3 = neighbour R d 1 := by
    change R.vertOf (R.phi (R.phi (R.alpha d))) = R.vertOf (R.alpha ((R.rho ^ 1) d))
    have first : R.phi (R.alpha d) = R.rho d := by
      change R.rho (R.alpha (R.alpha d)) = R.rho d
      rw [R.alpha_involutive]
    rw [first,pow_one]
    exact face_source R (R.rho d)
  have c2 : corner R d 2 = neighbour R d 4 := by
    have face := FanHoleStar.face_rim R d geometry five (Or.inl rfl) (0 : Fin 5)
    exact congrArg R.vertOf face
  fin_cases i
  · exact (FanHoleStar.neighbour_away R d 3).symm
  · change corner R d 1 ≠ neighbour R d 3
    rw [c1]
    exact fun same => (by decide : (0 : Fin 5) ≠ 3) (boundary R d geometry five simple same)
  · change corner R d 2 ≠ neighbour R d 3
    rw [c2]
    exact fun same => (by decide : (4 : Fin 5) ≠ 3) (boundary R d geometry five simple same)
  · change corner R d 3 ≠ neighbour R d 3
    rw [c3]
    exact fun same => (by decide : (1 : Fin 5) ≠ 3) (boundary R d geometry five simple same)

include geometry five simple in
theorem third_edge_reflected {w : V}
    (edge : (rotationPrimalGraph (flipped R d geometry five simple)).Adj (neighbour R d 3) w) :
    (rotationPrimalGraph R).Adj (neighbour R d 3) w := by
  obtain ⟨x,source,target⟩ := edge
  change R.D at x
  change flipLabel R d x = neighbour R d 3 at source
  change flipLabel R d (R.alpha x) = w at target
  have forward : x ≠ d := by
    intro same
    subst x
    rw [flipLabel_eq R d geometry (corners R d geometry five simple)] at source
    simp only [ite_true] at source
    exact third_away_corners R d geometry five simple 2 source
  have backward : x ≠ R.alpha d := by
    intro same
    subst x
    rw [flipLabel_eq R d geometry (corners R d geometry five simple)] at source
    simp only [R.alpha_fixfree,ite_false,ite_true] at source
    exact third_away_corners R d geometry five simple 3 source
  have reverseForward : R.alpha x ≠ d := by
    intro same
    exact backward ((R.alpha_involutive x).symm.trans (congrArg R.alpha same))
  have reverseBackward : R.alpha x ≠ R.alpha d := fun same => forward (R.alpha.injective same)
  rw [flip_label_away R d geometry (corners R d geometry five simple) x forward backward] at source
  rw [flip_label_away R d geometry (corners R d geometry five simple)
    (R.alpha x) reverseForward reverseBackward] at target
  exact ⟨x,source,target⟩

variable (minimum : ∀ v, 4 ≤ degree R v)

include geometry five simple minimum in
theorem flip_minimum (v : V) : 3 ≤ degree (flipped R d geometry five simple) v := by
  have count := degree_balance R d geometry (corners R d geometry five simple) v
  change degree (flipped R d geometry five simple) v +
    (if corner R d 0 = v then 1 else 0) + (if corner R d 1 = v then 1 else 0) =
    degree R v + (if corner R d 2 = v then 1 else 0) +
    (if corner R d 3 = v then 1 else 0) at count
  have old := minimum v
  have different : corner R d 0 ≠ corner R d 1 := fun same =>
    (by decide : (0 : Fin 4) ≠ 1) (corners R d geometry five simple same)
  by_cases a : corner R d 0 = v <;> by_cases b : corner R d 1 = v
  · exact (different (a.trans b.symm)).elim
  all_goals (simp only [a,b,ite_true,ite_false] at count; omega)

variable (nonadjacent : ¬ (rotationPrimalGraph R).Adj (neighbour R d 1) (neighbour R d 3))

include geometry five simple nonadjacent in
theorem legal : EulerianFourStar.LegalPair (flipped R d geometry five simple)
    (nextDart R d geometry five simple) := by
  constructor
  · rw [neighbour_zero,neighbour_two]
    exact fun same => (by decide : (1 : Fin 5) ≠ 3) (boundary R d geometry five simple same)
  · rw [neighbour_zero,neighbour_two]
    intro edge
    exact nonadjacent (third_edge_reflected R d geometry five simple edge.symm).symm

abbrev map := EulerianFourStar.reduced (flipped R d geometry five simple)
  (nextDart R d geometry five simple) (flip_sphere R d geometry five simple)
  (four R d geometry five simple) (flip_minimum R d geometry five simple minimum)
  (legal R d geometry five simple nonadjacent)

theorem spherical : Geometry (map R d geometry five simple minimum nonadjacent) :=
  EulerianFourStar.sphere_reduced (flipped R d geometry five simple)
    (nextDart R d geometry five simple) (flip_sphere R d geometry five simple)
    (four R d geometry five simple) (flip_minimum R d geometry five simple minimum)
    (legal R d geometry five simple nonadjacent)

theorem darts : Nat.card (map R d geometry five simple minimum nonadjacent).D + 12 =
    Nat.card R.D := by
  have count := EulerianFourStar.reduced_dart_count (flipped R d geometry five simple)
    (nextDart R d geometry five simple) (flip_sphere R d geometry five simple)
    (four R d geometry five simple) (flip_minimum R d geometry five simple minimum)
    (legal R d geometry five simple nonadjacent)
  simp only [Fintype.card_eq_nat_card] at count
  change Nat.card (map R d geometry five simple minimum nonadjacent).D + 12 = Nat.card R.D
    at count
  exact count

abbrev label (v : V) := EulerianFourStar.vertexLabel (flipped R d geometry five simple)
  (nextDart R d geometry five simple) (legal R d geometry five simple nonadjacent) v

theorem paired : label R d geometry five simple nonadjacent (neighbour R d 1) =
    label R d geometry five simple nonadjacent (neighbour R d 3) := by
  let F := flipped R d geometry five simple
  let x := nextDart R d geometry five simple
  let legal := PairHoleStar.legal R d geometry five simple nonadjacent
  have same : EulerianFourStar.vertexLabel F x legal (EulerianFourStar.neighbour F x 0) =
      EulerianFourStar.vertexLabel F x legal (EulerianFourStar.neighbour F x 2) :=
    Subtype.ext ((EulerianFourStar.label_first F x).trans (EulerianFourStar.label_third F x).symm)
  have first := congrArg (EulerianFourStar.vertexLabel F x legal)
    (neighbour_zero R d geometry five simple)
  have second := congrArg (EulerianFourStar.vertexLabel F x legal)
    (neighbour_two R d geometry five simple)
  exact first.symm.trans (same.trans second)

theorem preserved {u v : V} (awayU : u ≠ R.vertOf d) (awayV : v ≠ R.vertOf d)
    (edge : (rotationPrimalGraph R).Adj u v) :
    (rotationPrimalGraph (map R d geometry five simple minimum nonadjacent)).Adj
      (label R d geometry five simple nonadjacent u)
      (label R d geometry five simple nonadjacent v) := by
  have kept : (rotationPrimalGraph (flipped R d geometry five simple)).Adj u v := by
    obtain ⟨x,source,target⟩ := edge
    have forward : x ≠ d := fun same => awayU (source.symm.trans (congrArg R.vertOf same))
    have backward : x ≠ R.alpha d := by
      intro same
      apply awayV
      have value := congrArg (fun x => R.vertOf (R.alpha x)) same
      rw [R.alpha_involutive] at value
      exact target.symm.trans value
    have after := retained_edge R d geometry (corners R d geometry five simple) x forward backward
    simpa only [source,target] using after
  exact EulerianFourStar.edge_preserved_away (flipped R d geometry five simple)
    (nextDart R d geometry five simple) (flip_sphere R d geometry five simple)
    (four R d geometry five simple) (flip_minimum R d geometry five simple minimum)
    (legal R d geometry five simple nonadjacent)
    (by rw [next_at]; exact awayU) (by rw [next_at]; exact awayV) kept

def retainedColouring {Palette : Type*}
    (colour : (rotationPrimalGraph (map R d geometry five simple minimum nonadjacent)).Coloring
      Palette) :
    ((rotationPrimalGraph R).induce (({R.vertOf d} : Set V)ᶜ)).Coloring Palette :=
  .mk (fun v => colour (label R d geometry five simple nonadjacent v.val))
    (fun {u v} edge => colour.valid (preserved R d geometry five simple minimum nonadjacent
      u.property v.property edge))

theorem paired_colours {Palette : Type*}
    (colour : (rotationPrimalGraph (map R d geometry five simple minimum nonadjacent)).Coloring
      Palette) :
    colour (label R d geometry five simple nonadjacent (neighbour R d 1)) =
      colour (label R d geometry five simple nonadjacent (neighbour R d 3)) :=
  congrArg colour (paired R d geometry five simple nonadjacent)

theorem strict_darts : Nat.card (map R d geometry five simple minimum nonadjacent).D <
    Nat.card R.D := by
  have count := darts R d geometry five simple minimum nonadjacent
  omega

end
end FourColor.PairHoleStar
