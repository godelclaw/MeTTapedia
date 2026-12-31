import MettapediaFourColor.LocalSignIntegrate

/-!
# Competing directed paths across a marked edge

Give each oriented dart to one of two networks. The first runs between
faces. The other runs between vertices, with the opposite terminal
order. Both omit the marked edge. The two orientations of each edge
are allocated independently.

We measure net traversal in the rationals. A directed walk need not be
simple. Returning across an edge cancels its contribution exactly.
-/
namespace FourColor.Augment.Local.Sign.Net.Crossing
open SimpleGraph Finset Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24InducedHexCorridorTypes GoertzelV24TwoEdgeCutMinimality
open GoertzelV24BridgelessFaceTwoSided
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

open GoertzelV24StellarDualStructure
attribute [local instance] Classical.propDecidable
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (sph : BridgelessSphericalCubicMapData R)
  (m : R.D) (b : R.D → Prop)
def Away (d : R.D) := d ≠ m ∧ d ≠ R.alpha m

def Step (u v : V) := ∃ d : R.D, Away R m d ∧ ¬ b d ∧ R.vertOf d = u ∧ R.vertOf (R.alpha d) = v

def Seek (f g : OrbitFace R) := ∃ d : R.D, Away R m d ∧ b d ∧ left R d = f ∧ left R (R.alpha d) = g

def Across := Relation.ReflTransGen (Seek R m b) (left R m) (left R (R.alpha m))

def Around := Relation.ReflTransGen (Step R m b) (R.vertOf (R.alpha m)) (R.vertOf m)

def current (d : R.D) : R.D → ℚ := Pi.single d 1 - Pi.single (R.alpha d) 1

theorem measure (d : R.D) (p : V ⊕ E → ℚ) :
    current R d ⬝ᵥ positions R p = p (.inl (R.vertOf (R.alpha d))) - p (.inl (R.vertOf d)) := by
  rw [current,sub_dotProduct,single_dotProduct,single_dotProduct]
  change 1 * (p (.inr (R.edgeOf d)) - p (.inl (R.vertOf d))) -
    1 * (p (.inr (R.edgeOf (R.alpha d))) - p (.inl (R.vertOf (R.alpha d)))) = _
  rw [R.edge_alpha,one_mul,one_mul]
  abel

theorem transit {i j : V} (h : Relation.ReflTransGen (Step R m b) i j) :
    ∃ w : R.D → ℚ, w m = 0 ∧ (∀ d, b d → w d ≤ 0) ∧
      ∀ p : V ⊕ E → ℚ, w ⬝ᵥ positions R p = p (.inl j) - p (.inl i) := by
  induction h with
  | refl => exact ⟨0,rfl,fun _ _ => le_rfl,fun p => by simp⟩
  | tail _ a ih =>
    obtain ⟨d,⟨ne,off⟩,free,rfl,rfl⟩ := a
    obtain ⟨w,z,nonpos,eq⟩ := ih
    refine ⟨w + current R d,?_,?_,?_⟩
    · have h : m ≠ R.alpha d := fun c =>
        off ((R.alpha_involutive d).symm.trans (congrArg R.alpha c.symm))
      simp [current,z,Ne.symm ne,h]
    · intro a ha
      have neq : a ≠ d := by rintro rfl; contradiction
      rw [Pi.add_apply]
      apply add_nonpos (nonpos _ ha)
      rw [current,Pi.sub_apply,Pi.single_eq_of_ne neq]
      simp only [Pi.single_apply]
      split <;> norm_num
    intro p
    rw [add_dotProduct,eq,measure]
    abel

include sph in
theorem integrate (w : R.D → ℚ) (z : ∀ p, w ⬝ᵥ positions R p = 0) :
    ∃ q, sides R q = w := by
  have sz : Fintype.card R.D + 2 ≤ Fintype.card (OrbitFace R) + Fintype.card (V ⊕ E) := by
    rw [Fintype.card_sum]
    have e := sph.spherical.euler
    have d := R.card_darts_eq_twice_card_edges
    omega
  apply HexTurn.Net.realize (sides R) (positions R) (kernel_right R sph)
    (kernel_left R sph) sz _ w z
  intro q p
  rw [dotProduct_comm]
  exact difference R p q

include sph in
theorem height (h : Around R m b) :
    ∃ q : OrbitFace R → ℚ, q (left R m) = q (left R (R.alpha m)) + 1 ∧
      ∀ d, Away R m d → b d → q (left R d) ≤ q (left R (R.alpha d)) := by
  obtain ⟨w,z,le,flux⟩ := transit R m b h
  obtain ⟨q,hq⟩ := integrate R sph (w + current R m) (by
    intro p
    rw [add_dotProduct,flux,measure]
    abel)
  have no : R.alpha m ≠ m := by
    intro eq
    exact (BridgelessSphericalCubicMapData.orbitFacesTwoSided _ sph m)
      (congrArg (left R) eq.symm)
  have pts (d) : q (left R d) - q (left R (R.alpha d)) = w d + current R m d :=
    congrFun hq d
  refine ⟨q,?_,?_⟩
  · have eq := pts m
    simp only [z,zero_add,current,Pi.sub_apply,Pi.single_eq_same,
      Pi.single_eq_of_ne (Ne.symm no),sub_zero] at eq
    exact (sub_eq_iff_eq_add'.mp eq)
  intro d a v
  have eq := pts d
  rw [current,Pi.sub_apply,Pi.single_eq_of_ne a.1,Pi.single_eq_of_ne a.2,sub_zero,
    add_zero] at eq
  exact sub_nonpos.mp (eq.le.trans (le d v))

end
end FourColor.Augment.Local.Sign.Net.Crossing
