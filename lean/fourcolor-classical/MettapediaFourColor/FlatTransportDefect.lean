import MettapediaFourColor.FlatDartTransport
import Mettapedia.GraphTheory.FourColor.GoertzelV24StellarRotationSystem

/-!
# A two-dimensional native development must encounter a defect

The two translations read actual triangular faces. Their six short words
reach every neighbour of a six-valent source. If a translation orbit had
only six-valent sources, connectedness would make every vertex six-valent,
contradicting spherical curvature. This supplies a defect encounter, not
injectivity, a simple collision boundary or a colouring reduction.
-/
namespace FourColor.FlatTransportDefect
open Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor EulerianSphere
open GoertzelV24WordReachability GoertzelV24StellarRotationSystem
open FlatDartTransport

noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (geometry : Geometry R)

def moves : List (Perm R.D) := [along R, across R]

private theorem source_inverse (d : R.D) : R.vertOf (R.rho⁻¹ d) = R.vertOf d := by
  have same := R.vert_rho (R.rho⁻¹ d)
  simpa using same.symm

private theorem source_inverse_power (n : ℕ) (d : R.D) :
    R.vertOf (((R.rho⁻¹)^n) d) = R.vertOf d := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',Perm.mul_apply,source_inverse R,ih]

private theorem inverse_flip : R.alpha⁻¹ = R.alpha := by
  ext d
  apply R.alpha.injective
  simp [R.alpha_involutive]

include geometry in
private theorem inverse_period (d : R.D) (six : degree R (R.vertOf d) = 6)
    (j : ℕ) (small : j ≤ 6) : ((R.rho⁻¹)^j) d = (R.rho^(6-j)) d := by
  have period := EulerianDartGeometry.vertex_period R geometry d
  rw [six] at period
  apply (R.rho^j).injective
  change (R.rho^j * (R.rho⁻¹)^j) d = (R.rho^j * R.rho^(6-j)) d
  rw [show R.rho^j * (R.rho⁻¹)^j = 1 by group,
    ← pow_add, Nat.add_sub_of_le small]
  exact period.symm

private theorem inverse_move (g : Perm R.D) (member : g ∈ moves R) (d : R.D) :
    WordReachable (moves R) d (g⁻¹ d) := by
  have path := (wordReachable_step member (g⁻¹ d)).symm
  simpa using path

include geometry in
/-- Every original neighbour is the source of a short translation word.
The witness is a full directed native edge throughout. -/
theorem star_reached (d : R.D) (six : degree R (R.vertOf d) = 6) (j : Fin 6) :
    ∃ q : R.D, WordReachable (moves R) d q ∧
      R.vertOf q = R.vertOf (R.alpha ((R.rho^j.val) d)) := by
  have along_step (q : R.D) := wordReachable_step (L := moves R)
    (g := along R) (by simp [moves]) q
  have across_step (q : R.D) := wordReachable_step (L := moves R)
    (g := across R) (by simp [moves]) q
  have along_back (q : R.D) := inverse_move R (along R) (by simp [moves]) q
  have across_back (q : R.D) := inverse_move R (across R) (by simp [moves]) q
  have flip_inv := inverse_flip R
  have inverse_braid : R.alpha * R.rho⁻¹ * R.alpha = R.rho * R.alpha * R.rho := by
    have same := congrArg Inv.inv (triangular_braid R geometry)
    simpa only [mul_inv_rev, inv_inv, flip_inv, mul_assoc] using same
  have upper_word : (along R)⁻¹ * across R = R.rho * R.alpha * R.rho^2 := by
    calc
      _ = R.alpha * R.rho⁻¹ * R.alpha * R.rho := by
        unfold along across
        rw [mul_inv_rev, flip_inv]
        group
      _ = _ := by rw [inverse_braid]; simp only [pow_two,mul_assoc]
  have lower_word : (across R)⁻¹ * along R = (R.rho⁻¹)^2 * R.alpha * R.rho⁻¹ := by
    calc
      _ = R.rho⁻¹ * (R.alpha * R.rho * R.alpha) := by
        unfold along across
        simp only [mul_inv_rev, flip_inv]
        group
      _ = _ := by rw [triangular_braid R geometry]; group
  have along_inv : (along R)⁻¹ = R.alpha * (R.rho⁻¹)^3 := by
    unfold along
    rw [mul_inv_rev, flip_inv]
    group
  have across_inv : (across R)⁻¹ = R.rho⁻¹ * R.alpha * (R.rho⁻¹)^2 := by
    unfold across
    simp only [mul_inv_rev, flip_inv]
    group
  fin_cases j
  · refine ⟨along R d,along_step d,?_⟩
    change R.vertOf ((R.rho^3) (R.alpha d)) = _
    simpa only [pow_zero,Equiv.Perm.one_apply] using vertOf_rho_pow R 3 (R.alpha d)
  · refine ⟨across R d,across_step d,?_⟩
    change R.vertOf ((R.rho^2) (R.alpha (R.rho d))) = _
    simpa only [pow_one] using vertOf_rho_pow R 2 (R.alpha (R.rho d))
  · refine ⟨(along R)⁻¹ (across R d),
      (across_step d).trans (along_back (across R d)),?_⟩
    change R.vertOf (((along R)⁻¹ * across R) d) = _
    rw [upper_word]
    exact R.vert_rho _
  · refine ⟨(along R)⁻¹ d,along_back d,?_⟩
    rw [along_inv]
    change R.vertOf (R.alpha (((R.rho⁻¹)^3) d)) = _
    rw [inverse_period R geometry d six 3 (by omega)]
  · refine ⟨(across R)⁻¹ d,across_back d,?_⟩
    rw [across_inv]
    change R.vertOf (R.rho⁻¹ (R.alpha (((R.rho⁻¹)^2) d))) = _
    rw [source_inverse R]
    rw [inverse_period R geometry d six 2 (by omega)]
  · refine ⟨(across R)⁻¹ (along R d),
      (along_step d).trans (across_back (along R d)),?_⟩
    change R.vertOf (((across R)⁻¹ * along R) d) = _
    rw [lower_word]
    change R.vertOf (((R.rho⁻¹)^2) (R.alpha (R.rho⁻¹ d))) = _
    rw [source_inverse_power R]
    rw [show R.rho⁻¹ d = (R.rho^5) d by
      simpa only [pow_one] using inverse_period R geometry d six 1 (by omega)]

include geometry in
theorem neighbour_reached (d e : R.D) (same : R.vertOf d = R.vertOf e)
    (six : degree R (R.vertOf d) = 6) :
    ∃ q : R.D, WordReachable (moves R) d q ∧ R.vertOf q = R.vertOf (R.alpha e) := by
  obtain ⟨j,bound,equal⟩ :=
    (EulerianDartGeometry.vertex_cycle R geometry (R.vertOf d)).exists_pow_eq (a := d) (b := e)
      (by simp [RotationSystem.dartsAt])
      (by simp [RotationSystem.dartsAt,same])
  change j < degree R (R.vertOf d) at bound
  rw [six] at bound
  obtain ⟨q,path,source⟩ := star_reached R geometry d six ⟨j,bound⟩
  change R.vertOf q = R.vertOf (R.alpha ((R.rho^j) d)) at source
  exact ⟨q,path,by rwa [equal] at source⟩

include geometry in
/-- No translation orbit on a five/six sphere can avoid every pentagon.
This does not assert that either one-dimensional direction hits one. -/
theorem defect_encounter (degrees : ∀ v, degree R v = 5 ∨ degree R v = 6) (root : R.D) :
    ∃ d : R.D, WordReachable (moves R) root d ∧ degree R (R.vertOf d) = 5 := by
  by_contra absent
  have regular (d : R.D) (path : WordReachable (moves R) root d) :
      degree R (R.vertOf d) = 6 :=
    (degrees _).resolve_left (fun five => absent ⟨d,path,five⟩)
  have reaches (v : V) : ∃ d : R.D, WordReachable (moves R) root d ∧ R.vertOf d = v := by
    have path := (SimpleGraph.reachable_iff_reflTransGen _ _).mp
      (geometry.connected (R.vertOf root) v)
    induction path with
    | refl => exact ⟨root,.refl _ _,rfl⟩
    | @tail u v prior edge ih =>
      obtain ⟨d,path,source⟩ := ih
      obtain ⟨e,first,last⟩ := edge
      obtain ⟨q,next,target⟩ := neighbour_reached R geometry d e
        (source.trans first.symm) (regular d path)
      exact ⟨q,path.trans next,target.trans last⟩
  have allSix (v : V) : degree R v = 6 := by
    obtain ⟨d,path,rfl⟩ := reaches v
    exact regular d path
  have total := EulerianSphere.curvature R geometry
  simp only [allSix, Nat.cast_ofNat, sub_self, Finset.sum_const_zero] at total
  omega

def step (b : Bool) : Perm R.D := if b then across R else along R

def follow (root : R.D) : List Bool → R.D
  | [] => root
  | b :: tail => follow (step R b root) tail

theorem follow_append (root : R.D) (first last : List Bool) :
    follow R root (first ++ last) = follow R (follow R root first) last := by
  induction first generalizing root with
  | nil => rfl
  | cons b tail ih => exact ih (step R b root)

private theorem transcript {root d : R.D} (path : WordReachable (moves R) root d) :
    ∃ code : List Bool, follow R root code = d := by
  induction path with
  | refl => exact ⟨[],rfl⟩
  | @tail d e prior edge ih =>
    obtain ⟨code,rfl⟩ := ih
    obtain ⟨g,member,rfl⟩ := edge
    simp only [moves,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl
    · exact ⟨code ++ [false],by rw [follow_append]; rfl⟩
    · exact ⟨code ++ [true],by rw [follow_append]; rfl⟩

include geometry in
/-- There is an actual facial-transport transcript whose first nonregular
source is a pentagon. Self-intersection may occur earlier and is separate. -/
theorem first_defect (degrees : ∀ v, degree R v = 5 ∨ degree R v = 6) (root : R.D) :
    ∃ code : List Bool,
      degree R (R.vertOf (follow R root code)) = 5 ∧
      ∀ j < code.length, degree R (R.vertOf (follow R root (code.take j))) = 6 := by
  classical
  obtain ⟨d,path,five⟩ := defect_encounter R geometry degrees root
  obtain ⟨code,rfl⟩ := transcript R path
  have existsLength : ∃ n : ℕ, ∃ code : List Bool, code.length = n ∧
      degree R (R.vertOf (follow R root code)) = 5 := ⟨code.length,code,rfl,five⟩
  obtain ⟨chosen,length,last⟩ := Nat.find_spec existsLength
  refine ⟨chosen,last,?_⟩
  intro j before
  apply (degrees _).resolve_left
  intro bad
  have short : j < Nat.find existsLength := by omega
  apply Nat.find_min existsLength short
  exact ⟨chosen.take j,by simp [List.length_take,Nat.min_eq_left (by omega : j ≤ chosen.length)],bad⟩

end
end FourColor.FlatTransportDefect
