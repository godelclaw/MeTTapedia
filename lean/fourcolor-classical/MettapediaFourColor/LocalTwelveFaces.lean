import Mettapedia.GraphTheory.FourColor.GoertzelV24InducedHexCorridorTypes
import Mettapedia.GraphTheory.FourColor.GoertzelV24TwoEdgeCutMinimality

/-!
# Twelve pentagons with short neighbours

Count incidences with multiplicity on the actual facial orbits. A pentagon
without a pentagonal neighbour or three hexagonal incidences can send a
unit across at least three edges to larger faces. Two such units cannot
arrive consecutively. A face of size n ≥ 7 can receive at most ⌊n/2⌋
units, which is at most 3(n−6). Euler leaves at least twelve pentagons
outside this accounting, even when large faces occur.
-/

namespace FourColor.Augment.Local.ShortFaces
open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24InducedHexCorridorTypes GoertzelV24TwoEdgeCutMinimality

noncomputable section
attribute [local instance] Classical.propDecidable
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E)

abbrev size (f : OrbitFace R) := (orbitFaceDarts R f).card

def across (d : R.D) := size R (dartOrbitFace R (R.alpha d))

def Good (f : OrbitFace R) : Prop :=
  size R f = 5 ∧ ((∃ d ∈ orbitFaceDarts R f, across R d = 5) ∨
    3 ≤ ((orbitFaceDarts R f).filter fun d => across R d = 6).card)

def pay (d : R.D) : Prop :=
  size R (dartOrbitFace R d) = 5 ∧ ¬Good R (dartOrbitFace R d) ∧ 7 ≤ across R d

def outflow (f : OrbitFace R) :=
  ((orbitFaceDarts R f).filter (pay R)).card

def inflow (f : OrbitFace R) :=
  ((orbitFaceDarts R f).filter fun d => pay R (R.alpha d)).card

theorem balance : ∑ f, outflow R f = ∑ f, inflow R f := by
  classical
  calc
    _ = ∑ d : R.D, if pay R d then 1 else 0 := by
      simp only [outflow, Finset.card_eq_sum_ones, Finset.sum_filter]
      exact Finset.sum_fiberwise Finset.univ (dartOrbitFace R) _
    _ = ∑ d : R.D, if pay R (R.alpha d) then 1 else 0 :=
      (Equiv.sum_comp R.alpha (fun d => if pay R d then (1 : ℕ) else 0)).symm
    _ = _ := by
      simp only [inflow, Finset.card_eq_sum_ones, Finset.sum_filter]
      exact (Finset.sum_fiberwise Finset.univ (dartOrbitFace R) _).symm

theorem pays_three (low : ∀ f, 5 ≤ size R f)
    (f : OrbitFace R) (pent : size R f = 5) (bad : ¬Good R f) :
    3 ≤ outflow R f := by
  have cap : ¬3 ≤ ((orbitFaceDarts R f).filter fun d => across R d = 6).card :=
    fun h => bad ⟨pent, .inr h⟩
  have sub : ((orbitFaceDarts R f).filter fun d => ¬across R d = 6) ⊆
      (orbitFaceDarts R f).filter (pay R) := by
    intro d h
    obtain ⟨m,n⟩ := Finset.mem_filter.mp h
    refine Finset.mem_filter.mpr ⟨m,?_⟩
    have ne : across R d ≠ 5 := fun e => bad ⟨pent,.inl ⟨d,m,e⟩⟩
    have l : 5 ≤ across R d := low _
    unfold pay
    rw [(mem_orbitFaceDarts_iff R f d).mp m]
    exact ⟨pent,bad,by omega⟩
  have h := Finset.card_filter_add_card_filter_not (s := orbitFaceDarts R f)
    (fun d => across R d = 6)
  apply le_trans _ (Finset.card_le_card sub)
  unfold size at pent
  omega

/-- At the vertex shared by two consecutive receiving darts, their two
opposite faces meet along the third edge. -/
theorem separated (sphere : BridgelessSphericalCubicMapData R)
    (d : R.D) (u : pay R (R.alpha d)) (v : pay R (R.alpha (R.phi d))) : False := by
  let z := R.phi (R.alpha (R.phi d))
  have b : R.phi (R.alpha z) = R.alpha d := by
    simp only [z, RotationSystem.phi_apply, R.alpha_involutive]
    exact rho_cube_apply_of_isCubic R sphere.spherical.cubic sphere.vertexRotationCyclic _
  apply v.2.1
  refine ⟨v.1,.inl ⟨z,(mem_orbitFaceDarts_iff _ _ _).mpr (dartOrbitFace_phi_eq _ _),?_⟩⟩
  unfold across
  rw [← dartOrbitFace_phi_eq R (R.alpha z),b]
  exact u.1

theorem capacity (sphere : BridgelessSphericalCubicMapData R) (f : OrbitFace R) :
    2 * inflow R f ≤ size R f := by
  let s := orbitFaceDarts R f
  let p := fun d => pay R (R.alpha d)
  have le : (s.filter p).card ≤ (s.filter fun d => ¬p d).card := by
    apply Finset.card_le_card_of_injOn R.phi _ R.phi.injective.injOn
    intro d h
    obtain ⟨m,u⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨(mem_orbitFaceDarts_iff R _ _).mpr
      ((dartOrbitFace_phi_eq R d).trans ((mem_orbitFaceDarts_iff R f d).mp m)),
      separated R sphere d u⟩
  rw [two_mul]
  exact (Nat.add_le_add_left le _).trans_eq (Finset.card_filter_add_card_filter_not p)

theorem local_bound (sphere : BridgelessSphericalCubicMapData R) (low : ∀ f, 5 ≤ size R f)
    (f : OrbitFace R) :
    18 + inflow R f ≤ 3 * size R f + outflow R f + (if Good R f then 3 else 0) := by
  by_cases large : 7 ≤ size R f
  · have c := capacity R sphere f
    omega
  have empty : inflow R f = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro d h
    obtain ⟨m,u⟩ := Finset.mem_filter.mp h
    have w := u.2.2
    unfold across at w
    rw [R.alpha_involutive, (mem_orbitFaceDarts_iff R f d).mp m] at w
    exact large w
  have l := low f
  split
  · omega
  next b =>
    by_cases h : size R f = 5
    · have a := pays_three R low f h b
      omega
    omega

/-- Twelve distinct quotient faces qualify. The hexagons are counted
by positions on a face, so no simplicity of the dual is needed. -/
theorem twelve (sphere : BridgelessSphericalCubicMapData R) (low : ∀ f, 5 ≤ size R f) :
    12 ≤ (Finset.univ.filter (Good R)).card := by
  have total := Finset.sum_le_sum (s := Finset.univ) (fun f _ => local_bound R sphere low f)
  have count : (∑ f, if Good R f then (3 : ℕ) else 0) =
      (Finset.univ.filter (Good R)).card * 3 := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  have sizes : ∑ f, size R f = Fintype.card R.D := sum_card_orbitFaceDarts_eq_card_darts R
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,smul_eq_mul,← Finset.mul_sum,sizes,count,balance] at total
  have h := R.card_darts_eq_three_times_card_vertices sphere.spherical.cubic
  have e := R.card_darts_eq_twice_card_edges
  have a := sphere.spherical.euler
  omega

end
end FourColor.Augment.Local.ShortFaces
