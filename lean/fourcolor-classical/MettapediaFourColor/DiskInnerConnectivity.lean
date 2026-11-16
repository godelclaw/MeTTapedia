import MettapediaFourColor.TriangularDiskDoubleCount
import Mettapedia.GraphTheory.FourColor.GoertzelV24StellarRotationSystem

/-!
# Inner-face connectivity supplied by actual disk geometry

Deleting one simple outer facial walk leaves a connected inner development.
At each boundary vertex only one outgoing outer dart is missing from its
cyclic star, so the retained star is one path. Interior stars remain whole.
Every old edge has an inner incident face when degrees are at least two.
-/
namespace FourColor.TriangularDiskDouble
open Equiv Equiv.Perm SimpleGraph Mettapedia.GraphTheory.FourColor EulerianSphere
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24WordReachability GoertzelV24StellarRotationSystem

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E)

def mate (d : Inner R) : Inner R :=
  if h : exposed R d then d else ⟨R.alpha d.val,h⟩

theorem mate_mate (d : Inner R) : mate R (mate R d) = d := by
  by_cases h : exposed R d
  · simp only [mate,dif_pos h]
  · have first : mate R d = (⟨R.alpha d.val,h⟩ : Inner R) := by simp only [mate,dif_neg h]
    rw [first]
    have back : ¬ exposed R (⟨R.alpha d.val,h⟩ : Inner R) := by
      change dartOrbitFace R (R.alpha (R.alpha d.val)) ≠ outer R
      simpa only [R.alpha_involutive] using d.property
    simp only [mate,dif_neg back]
    exact Subtype.ext (R.alpha_involutive d.val)

def innerAlpha : Perm (Inner R) := ⟨mate R,mate R,mate_mate R,mate_mate R⟩
def innerMoves : List (Perm (Inner R)) := [innerPhi R,innerAlpha R]

private theorem star_cycle (cyclic : VertexRotationCyclic R) (v : V) :
    R.rho.IsCycleOn (R.dartsAt v) := by
  refine ⟨⟨?_,R.rho.injective.injOn,?_⟩,?_⟩
  · intro d hd
    change d ∈ R.dartsAt v at hd
    change R.rho d ∈ R.dartsAt v
    simpa only [RotationSystem.dartsAt,Finset.mem_filter,Finset.mem_univ,true_and,
      R.vert_rho] using hd
  · intro d hd
    change d ∈ R.dartsAt v at hd
    refine ⟨R.rho.symm d,?_,R.rho.apply_symm_apply d⟩
    have same := R.vert_rho (R.rho.symm d)
    rw [R.rho.apply_symm_apply] at same
    change R.rho.symm d ∈ R.dartsAt v
    simpa only [RotationSystem.dartsAt,Finset.mem_filter,Finset.mem_univ,true_and,
      ← same] using hd
  · intro d hd e he
    apply cyclic
    change d ∈ R.dartsAt v at hd
    change e ∈ R.dartsAt v at he
    have first : R.vertOf d = v := by simpa only [RotationSystem.dartsAt,
      Finset.mem_filter,Finset.mem_univ,true_and] using hd
    have last : R.vertOf e = v := by simpa only [RotationSystem.dartsAt,
      Finset.mem_filter,Finset.mem_univ,true_and] using he
    exact first.trans last.symm

theorem edges_have_inner_face
    (cyclic : VertexRotationCyclic R)
    (simple : Function.Injective (fun d : OuterDart R => R.vertOf d.val))
    (minimum : ∀ v, 2 ≤ degree R v) (d : R.D) :
    dartOrbitFace R d ≠ outer R ∨ dartOrbitFace R (R.alpha d) ≠ outer R := by
  by_contra absent
  push Not at absent
  have rotated : dartOrbitFace R (R.rho d) = outer R := by
    have same := dartOrbitFace_phi_eq R (R.alpha d)
    change dartOrbitFace R (R.rho (R.alpha (R.alpha d))) = _ at same
    rwa [R.alpha_involutive,absent.2] at same
  have fixed : R.rho d = d := congrArg Subtype.val
    (simple (a₁ := ⟨R.rho d,rotated⟩) (a₂ := ⟨d,absent.1⟩) (R.vert_rho d))
  have divides := ((star_cycle R cyclic (R.vertOf d)).pow_apply_eq
    (by simp [RotationSystem.dartsAt])).mp (show (R.rho^1) d = d by simpa using fixed)
  have small := Nat.le_of_dvd (by omega : 0 < (1 : ℕ)) divides
  have lower := minimum (R.vertOf d)
  change degree R (R.vertOf d) ≤ 1 at small
  omega

theorem inner_corners_cover
    (simple : Function.Injective (fun d : OuterDart R => R.vertOf d.val))
    (minimum : ∀ v, 2 ≤ degree R v) :
    Function.Surjective (fun d : Inner R => R.vertOf d.val) := by
  intro v
  have two : 1 < (R.dartsAt v).card := by
    have bound := minimum v
    change 2 ≤ (R.dartsAt v).card at bound
    omega
  obtain ⟨a,ha,b,hb,different⟩ := Finset.one_lt_card.mp two
  have first : R.vertOf a = v := by simpa [RotationSystem.dartsAt] using ha
  have second : R.vertOf b = v := by simpa [RotationSystem.dartsAt] using hb
  by_cases left : dartOrbitFace R a = outer R
  · have right : dartOrbitFace R b ≠ outer R := by
      intro same
      exact different (congrArg Subtype.val
        (simple (a₁ := ⟨a,left⟩) (a₂ := ⟨b,same⟩) (first.trans second.symm)))
    exact ⟨⟨b,right⟩,second⟩
  · exact ⟨⟨a,left⟩,first⟩

theorem inside_rotation_step (d : Inner R)
    (live : dartOrbitFace R (R.rho d.val) ≠ outer R) :
    WordReachable (innerMoves R) d ⟨R.rho d.val,live⟩ := by
  have unexposed : ¬ exposed R d := by
    intro wrong
    apply live
    have same := dartOrbitFace_phi_eq R (R.alpha d.val)
    change dartOrbitFace R (R.rho (R.alpha (R.alpha d.val))) = _ at same
    rwa [R.alpha_involutive,wrong] at same
  have path := (wordReachable_step (L := innerMoves R) (g := innerAlpha R)
    (by simp [innerMoves]) d).trans
      (wordReachable_step (g := innerPhi R) (by simp [innerMoves]) (innerAlpha R d))
  have same : innerPhi R (innerAlpha R d) = ⟨R.rho d.val,live⟩ := by
    apply Subtype.ext
    simp only [innerAlpha,Equiv.coe_fn_mk,mate,dif_neg unexposed,phi_val]
    change R.rho (R.alpha (R.alpha d.val)) = _
    rw [R.alpha_involutive]
  rwa [same] at path

theorem inside_rotation_path (d : Inner R) (n : ℕ)
    (live : ∀ j ≤ n, dartOrbitFace R ((R.rho^j) d.val) ≠ outer R) :
    WordReachable (innerMoves R) d ⟨(R.rho^n) d.val,live n le_rfl⟩ := by
  induction n with
  | zero => exact .refl _ _
  | succ n ih =>
    have first := ih (fun j before => live j (by omega))
    have next := inside_rotation_step R ⟨(R.rho^n) d.val,live n (by omega)⟩
      (by simpa only [pow_succ',Perm.mul_apply] using live (n+1) le_rfl)
    simpa only [pow_succ',Perm.mul_apply] using first.trans next

theorem inner_star_connected
    (cyclic : VertexRotationCyclic R)
    (simple : Function.Injective (fun d : OuterDart R => R.vertOf d.val))
    (d e : Inner R) (same : R.vertOf d.val = R.vertOf e.val) :
    WordReachable (innerMoves R) d e := by
  by_cases hasBoundary : boundary R (R.vertOf d.val)
  · obtain ⟨o,outerFace,source⟩ := hasBoundary
    have cyclicStar := star_cycle R cyclic (R.vertOf d.val)
    have ho : o ∈ R.dartsAt (R.vertOf d.val) := by simpa [RotationSystem.dartsAt] using source
    have hd : d.val ∈ R.dartsAt (R.vertOf d.val) := by simp [RotationSystem.dartsAt]
    have he : e.val ∈ R.dartsAt (R.vertOf d.val) := by simp [RotationSystem.dartsAt,same]
    have retained (j : ℕ) (positive : 0 < j) (short : j < degree R (R.vertOf d.val)) :
        dartOrbitFace R ((R.rho^j) o) ≠ outer R := by
      intro wrong
      have vertex : R.vertOf ((R.rho^j) o) = R.vertOf o := vertOf_rho_pow R j o
      have equal : (R.rho^j) o = o := congrArg Subtype.val
        (simple (a₁ := ⟨(R.rho^j) o,wrong⟩) (a₂ := ⟨o,outerFace⟩) vertex)
      have divides := (cyclicStar.pow_apply_eq ho).mp equal
      have lower := Nat.le_of_dvd positive divides
      change degree R (R.vertOf d.val) ≤ j at lower
      omega
    obtain ⟨n,bound,last⟩ := cyclicStar.exists_pow_eq ho hd
    have positive : 0 < n := by
      by_contra wrong
      have zero : n = 0 := by omega
      have equal : o = d.val := by simpa only [zero,pow_zero,Perm.one_apply] using last
      exact d.property (equal ▸ outerFace)
    have firstLive := retained 1 (by omega) (by change n < degree R (R.vertOf d.val) at bound; omega)
    let first : Inner R := ⟨R.rho o,by simpa only [pow_one] using firstLive⟩
    have fromFirst (x : Inner R) (hx : x.val ∈ R.dartsAt (R.vertOf d.val)) :
        WordReachable (innerMoves R) first x := by
      obtain ⟨k,before,finish⟩ := cyclicStar.exists_pow_eq ho hx
      change k < degree R (R.vertOf d.val) at before
      have positiveK : 0 < k := by
        by_contra wrong
        have zero : k = 0 := by omega
        have equal : o = x.val := by simpa only [zero,pow_zero,Perm.one_apply] using finish
        exact x.property (equal ▸ outerFace)
      have live : ∀ j ≤ k-1, dartOrbitFace R ((R.rho^j) first.val) ≠ outer R := by
        intro j small
        have equal : (R.rho^j) first.val = (R.rho^(j+1)) o := by
          change (R.rho^j) (R.rho o) = _
          rw [pow_succ,Perm.mul_apply]
        rw [equal]
        exact retained (j+1) (by omega) (by omega)
      have path := inside_rotation_path R first (k-1) live
      have endpoint : (⟨(R.rho^(k-1)) first.val,live (k-1) le_rfl⟩ : Inner R) = x := by
        apply Subtype.ext
        change (R.rho^(k-1)) (R.rho o) = x.val
        rw [← Perm.mul_apply,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ k)]
        exact finish
      rwa [endpoint] at path
    exact (fromFirst d hd).symm.trans (fromFirst e he)
  · obtain ⟨n,last⟩ := (cyclic d.val e.val same).exists_nat_pow_eq
    have live : ∀ j ≤ n, dartOrbitFace R ((R.rho^j) d.val) ≠ outer R := by
      intro j _ wrong
      apply hasBoundary
      exact ⟨(R.rho^j) d.val,wrong,vertOf_rho_pow R j d.val⟩
    have path := inside_rotation_path R d n live
    have endpoint : (⟨(R.rho^n) d.val,live n le_rfl⟩ : Inner R) = e := Subtype.ext last
    rwa [endpoint] at path

theorem inner_connected
    (cyclic : VertexRotationCyclic R)
    (simple : Function.Injective (fun d : OuterDart R => R.vertOf d.val))
    (minimum : ∀ v, 2 ≤ degree R v) (connected : (rotationPrimalGraph R).Connected)
    (d e : Inner R) : WordReachable (innerMoves R) d e := by
  have phiStep (q : Inner R) := wordReachable_step (L := innerMoves R)
    (g := innerPhi R) (by simp [innerMoves]) q
  have cross (a : Inner R) (v : V)
      (edge : (rotationPrimalGraph R).Adj (R.vertOf a.val) v) :
      ∃ q : Inner R, WordReachable (innerMoves R) a q ∧ R.vertOf q.val = v := by
    obtain ⟨old,source,target⟩ := edge
    rcases edges_have_inner_face R cyclic simple minimum old with first | second
    · let q : Inner R := ⟨old,first⟩
      have frontPath := inner_star_connected R cyclic simple a q source.symm
      refine ⟨innerPhi R q,frontPath.trans (phiStep q),?_⟩
      change R.vertOf (R.phi old) = v
      rw [source_phi]
      exact target
    · let q : Inner R := ⟨R.alpha old,second⟩
      have atSource : R.vertOf (innerPhi R q).val = R.vertOf a.val := by
        change R.vertOf (R.phi (R.alpha old)) = _
        rw [source_phi,R.alpha_involutive]
        exact source
      have frontPath := inner_star_connected R cyclic simple a (innerPhi R q) atSource.symm
      exact ⟨q,frontPath.trans (phiStep q).symm,target⟩
  have reaches (v : V) : ∃ q : Inner R,
      WordReachable (innerMoves R) d q ∧ R.vertOf q.val = v := by
    have path := (SimpleGraph.reachable_iff_reflTransGen _ _).mp
      (connected (R.vertOf d.val) v)
    induction path with
    | refl => exact ⟨d,.refl _ _,rfl⟩
    | @tail u v prior edge ih =>
      obtain ⟨a,frontPath,source⟩ := ih
      obtain ⟨q,next,last⟩ := cross a v (by rwa [source])
      exact ⟨q,frontPath.trans next,last⟩
  obtain ⟨q,frontPath,last⟩ := reaches (R.vertOf e.val)
  exact frontPath.trans (inner_star_connected R cyclic simple q e last)

end
end FourColor.TriangularDiskDouble
