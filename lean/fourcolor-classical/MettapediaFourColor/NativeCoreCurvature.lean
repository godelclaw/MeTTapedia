import MettapediaFourColor.EulerianSphere

/-!
# Curvature supplies a low-degree fringe on the literal native map

Parallel edges keep their separate dart occurrences. The number of distinct
neighbours is at most the native degree, which is enough for the one-core
curvature budget. No simplification of the map is required.
-/
namespace FourColor.NativeCoreCurvature

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (core : V)

def remoteFive : Finset V := Finset.univ.filter (fun v =>
  v ≠ core ∧ ¬ (rotationPrimalGraph R).Adj core v ∧ EulerianSphere.degree R v = 5)

def highFringe : Finset V := Finset.univ.filter (fun v =>
  (rotationPrimalGraph R).Adj core v ∧ 6 ≤ EulerianSphere.degree R v)

theorem neighbours_le_degree : (rotationPrimalGraph R).degree core ≤ EulerianSphere.degree R core := by
  rw [← SimpleGraph.card_neighborSet_eq_degree]
  let endpoint : {d // d ∈ (R).dartsAt core} → (rotationPrimalGraph R).neighborSet core :=
    fun d => ⟨(R).vertOf ((R).alpha d.val),
      ⟨d.val,(Finset.mem_filter.mp d.property).2,rfl⟩⟩
  have onto : Function.Surjective endpoint := by
    rintro ⟨v,d,source,target⟩
    refine ⟨⟨d,Finset.mem_filter.mpr ⟨Finset.mem_univ _,source⟩⟩,?_⟩
    exact Subtype.ext target
  calc
    _ ≤ Fintype.card {d // d ∈ (R).dartsAt core} := Fintype.card_le_of_surjective endpoint onto
    _ = EulerianSphere.degree R core := Fintype.card_coe _

theorem budget (geometry : Geometry R)
    (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v →
      5 ≤ EulerianSphere.degree R v)
    (fringe : ∀ v, (rotationPrimalGraph R).Adj core v → 5 ≤ EulerianSphere.degree R v) :
    6 + (highFringe R core).card ≤ (remoteFive R core).card := by
  have terms (v : V) : (6 - (EulerianSphere.degree R v : ℤ)) ≤
      (if v = core then 6 - (EulerianSphere.degree R core : ℤ) else 0) +
        (if (rotationPrimalGraph R).Adj core v then (1 : ℤ) else 0) +
        (if v ∈ remoteFive R core then (1 : ℤ) else 0) -
        (if v ∈ highFringe R core then (1 : ℤ) else 0) := by
    by_cases atCore : v = core
    · subst v
      simp [remoteFive,highFringe]
    · by_cases near : (rotationPrimalGraph R).Adj core v
      · have low := fringe v near
        by_cases high : 6 ≤ EulerianSphere.degree R v
        · have bound : 6 - (EulerianSphere.degree R v : ℤ) ≤ 0 := by omega
          simpa [remoteFive,highFringe,atCore,near,high] using bound
        · have five : EulerianSphere.degree R v = 5 := by omega
          simp [remoteFive,highFringe,atCore,near,five]
      · have low := remote v atCore near
        by_cases five : EulerianSphere.degree R v = 5
        · simp [remoteFive,highFringe,atCore,near,five]
        · have bound : 6 - (EulerianSphere.degree R v : ℤ) ≤ 0 := by omega
          simpa [remoteFive,highFringe,atCore,near,five] using bound
  have bound := Finset.sum_le_sum (s := Finset.univ) (fun v _ => terms v)
  have neighbourSet : Finset.univ.filter ((rotationPrimalGraph R).Adj core) =
      (rotationPrimalGraph R).neighborFinset core := by ext v; simp
  have neighbours : (∑ v : V, if (rotationPrimalGraph R).Adj core v then (1 : ℤ) else 0) =
      ((rotationPrimalGraph R).degree core : ℤ) := by
    rw [Finset.sum_boole,neighbourSet,SimpleGraph.card_neighborFinset_eq_degree]
  rw [EulerianSphere.curvature R geometry] at bound
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib] at bound
  rw [neighbours] at bound
  have capacity := neighbours_le_degree R core
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true] at bound
  have far : (∑ v : V, if v ∈ remoteFive R core then (1 : ℤ) else 0) =
      ((remoteFive R core).card : ℤ) := by simp
  have high : (∑ v : V, if v ∈ highFringe R core then (1 : ℤ) else 0) =
      ((highFringe R core).card : ℤ) := by simp
  rw [far,high] at bound
  omega

theorem supplied_low (geometry : Geometry R)
    (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v →
      5 ≤ EulerianSphere.degree R v)
    (few : (remoteFive R core).card ≤ 5) :
    ∃ v, (rotationPrimalGraph R).Adj core v ∧ EulerianSphere.degree R v ≤ 4 := by
  by_contra none
  have fringe : ∀ v, (rotationPrimalGraph R).Adj core v → 5 ≤ EulerianSphere.degree R v := by
    intro v edge
    by_contra low
    exact none ⟨v,edge,by omega⟩
  have bound := budget R core geometry remote fringe
  omega

end
end FourColor.NativeCoreCurvature
