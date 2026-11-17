import MettapediaFourColor.NativeCoreParity

/-!
# Geometry supplies an odd neighbour at a sparse odd fringe

An isolated three-valent core neighbour occupies a core dart whose next
rotation points at a six-valent vertex. These two dart sets are disjoint,
even when core edges are parallel. Euler curvature then forces at least
six odd vertices outside the core if every three-valent fringe vertex is
isolated from the other odd vertices.

Consequently a budget of five total odd vertices supplies an actual odd
neighbour for a three-valent fringe vertex. This is a geometric supplier,
not a three-deletion reconstruction theorem. The original twelve-remote-
five entry does not supply its stronger total-odd hypothesis.
-/
namespace FourColor.NativeThreeFringeSupply

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (core : V)

def threes : Finset V := Finset.univ.filter (fun v => v ≠ core ∧ degree R v = 3)

def marked : Finset R.D := (R.dartsAt core).filter
  (fun d => degree R (R.vertOf (R.alpha d)) = 3)

theorem packing (geometry : Geometry R)
    (near : ∀ v, v ≠ core → degree R v = 3 → (rotationPrimalGraph R).Adj core v)
    (isolated : ∀ v, v ≠ core → degree R v = 3 → ∀ w, w ≠ core →
      (rotationPrimalGraph R).Adj v w → degree R w = 6) :
    2 * (threes R core).card ≤ degree R core := by
  let A := marked R core
  have covers : Set.SurjOn (fun d : R.D => R.vertOf (R.alpha d))
      (A : Set R.D) (threes R core : Set V) := by
    intro v member
    obtain ⟨different,three⟩ := (Finset.mem_filter.mp member).2
    obtain ⟨d,source,target⟩ := near v different three
    refine ⟨d,?_,target⟩
    change d ∈ A
    exact Finset.mem_filter.mpr ⟨by simp [RotationSystem.dartsAt,source],by rwa [target]⟩
  have vertices := Finset.card_le_card_of_surjOn _ covers
  have first (d : R.D) (member : d ∈ A) :
      R.vertOf d = core ∧ degree R (R.vertOf (R.alpha d)) = 3 := by
    obtain ⟨source,three⟩ := Finset.mem_filter.mp member
    exact ⟨(Finset.mem_filter.mp source).2,three⟩
  have next_six (d : R.D) (member : d ∈ A) :
      degree R (R.vertOf (R.alpha (R.rho d))) = 6 := by
    obtain ⟨source,three⟩ := first d member
    have away : R.vertOf (R.alpha d) ≠ core := by
      rw [← source]
      exact (R.no_self_loops d).symm
    have nextAway : R.vertOf (R.alpha (R.rho d)) ≠ core := by
      have different := (R.no_self_loops (R.rho d)).symm
      rwa [R.vert_rho,source] at different
    exact isolated _ away three _ nextAway
      (EulerianFourStar.consecutive_neighbour_edge R geometry d)
  have disjoint : Disjoint A (A.image R.rho) := by
    apply Finset.disjoint_left.mpr
    intro d member image
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp image
    have six := next_six e he
    have three := (first (R.rho e) member).2
    omega
  have subset : A ∪ A.image R.rho ⊆ R.dartsAt core := by
    intro d member
    rcases Finset.mem_union.mp member with left | right
    · exact (Finset.mem_filter.mp left).1
    · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp right
      simp only [RotationSystem.dartsAt,Finset.mem_filter,Finset.mem_univ,true_and,R.vert_rho]
      exact (first e he).1
  have count := Finset.card_le_card subset
  rw [Finset.card_union_of_disjoint disjoint,
    Finset.card_image_of_injective _ R.rho.injective] at count
  change A.card + A.card ≤ degree R core at count
  omega

theorem curvature_balance (geometry : Geometry R)
    (degrees : ∀ v, v ≠ core → degree R v = 3 ∨ degree R v = 5 ∨ degree R v = 6) :
    degree R core + 6 = 2 * (threes R core).card +
      (NativeCoreParity.oddOutside R core).card := by
  have terms (v : V) : (6 - (degree R v : ℤ)) =
      (if v = core then 6 - (degree R core : ℤ) else 0) +
        2 * (if v ∈ threes R core then (1 : ℤ) else 0) +
        (if v ∈ NativeCoreParity.oddOutside R core then (1 : ℤ) else 0) := by
    by_cases atCore : v = core
    · subst v
      simp [threes,NativeCoreParity.oddOutside]
    · rcases degrees v atCore with h | h | h <;>
        norm_num [threes,NativeCoreParity.oddOutside,atCore,h,Nat.odd_iff]
  have balance := Finset.sum_congr (s₁ := (Finset.univ : Finset V)) rfl (fun v _ => terms v)
  rw [EulerianSphere.curvature R geometry] at balance
  simp only [Finset.sum_add_distrib] at balance
  rw [← Finset.mul_sum] at balance
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true] at balance
  have threesCount : (∑ v : V, if v ∈ threes R core then (1 : ℤ) else 0) =
      ((threes R core).card : ℤ) := by simp
  have oddCount : (∑ v : V, if v ∈ NativeCoreParity.oddOutside R core then (1 : ℤ) else 0) =
      ((NativeCoreParity.oddOutside R core).card : ℤ) := by simp
  rw [threesCount,oddCount] at balance
  omega

theorem isolated_budget_lower (geometry : Geometry R)
    (degrees : ∀ v, v ≠ core → degree R v = 3 ∨ degree R v = 5 ∨ degree R v = 6)
    (near : ∀ v, v ≠ core → degree R v = 3 → (rotationPrimalGraph R).Adj core v)
    (isolated : ∀ v, v ≠ core → degree R v = 3 → ∀ w, w ≠ core →
      (rotationPrimalGraph R).Adj v w → degree R w = 6) :
    6 ≤ (NativeCoreParity.oddOutside R core).card := by
  have lower := packing R core geometry near isolated
  have balance := curvature_balance R core geometry degrees
  omega

theorem supplied (geometry : Geometry R)
    (degrees : ∀ v, v ≠ core → degree R v = 3 ∨ degree R v = 5 ∨ degree R v = 6)
    (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
    (few : (NativeCoreParity.oddOutside R core).card ≤ 5) :
    ∃ v, v ≠ core ∧ degree R v = 3 ∧ (rotationPrimalGraph R).Adj core v ∧
      ∃ w, w ≠ core ∧ (rotationPrimalGraph R).Adj v w ∧ Odd (degree R w) := by
  have near (v : V) (different : v ≠ core) (three : degree R v = 3) :
      (rotationPrimalGraph R).Adj core v := by
    by_contra absent
    have lower := remote v different absent
    omega
  by_contra absent
  have isolated (v : V) (different : v ≠ core) (three : degree R v = 3)
      (w : V) (away : w ≠ core) (edge : (rotationPrimalGraph R).Adj v w) :
      degree R w = 6 := by
    rcases degrees w away with h | h | h
    · exact False.elim (absent ⟨v,different,three,near v different three,
        w,away,edge,by rw [h]; decide⟩)
    · exact False.elim (absent ⟨v,different,three,near v different three,
        w,away,edge,by rw [h]; decide⟩)
    · exact h
  have lower := isolated_budget_lower R core geometry degrees near isolated
  omega

theorem ordered (geometry : Geometry R)
    (minimum : ∀ v, 3 ≤ degree R v)
    (upper : ∀ v, v ≠ core → degree R v ≤ 6)
    (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
    (few : (NativeCoreParity.oddOutside R core).card ≤ 5) :
    (∃ v, v ≠ core ∧ degree R v = 4 ∧ (rotationPrimalGraph R).Adj core v) ∨
      (∃ v, v ≠ core ∧ degree R v = 3 ∧ (rotationPrimalGraph R).Adj core v ∧
        ∃ w, w ≠ core ∧ (rotationPrimalGraph R).Adj v w ∧ Odd (degree R w)) := by
  by_cases four : ∃ v, v ≠ core ∧ degree R v = 4
  · obtain ⟨v,different,degree⟩ := four
    have near : (rotationPrimalGraph R).Adj core v := by
      by_contra absent
      have lower := remote v different absent
      omega
    exact Or.inl ⟨v,different,degree,near⟩
  · apply Or.inr
    have degrees (v : V) (different : v ≠ core) :
        degree R v = 3 ∨ degree R v = 5 ∨ degree R v = 6 := by
      have lower := minimum v
      have higher := upper v different
      have notFour : degree R v ≠ 4 := fun h => four ⟨v,different,h⟩
      omega
    exact supplied R core geometry degrees remote few

end
end FourColor.NativeThreeFringeSupply
