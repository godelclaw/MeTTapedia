import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mettapedia.Combinatorics.WitnessRigidity.TreeTransportValue

/-!
# Lifting a finitely supported law along arbitrary realizations

The realization may change the carrier. Pulling back every scalar test
preserves the expectation, including optimal and precommitted losses.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.TreeTransport
open Finset JointTest
open scoped Classical


variable {A B : Type*}

def expect (p : PMF A) (f : A → ℝ) : ℝ := ∑' a, (p a).toReal * f a

theorem finite_expect {p : PMF A} (h : p.support.Finite) (f : A → ℝ) :
    expect p f = ∑ a ∈ h.toFinset, (p a).toReal * f a := by
  apply tsum_eq_sum
  intro a ha
  have he := (p.apply_eq_zero_iff a).mpr (by simpa using ha)
  simp [he]

theorem expect_map {p : PMF A} (h : p.support.Finite) (f : A → B) (g : B → ℝ) :
    expect (p.map f) g = expect p (g ∘ f) := by
  have hm : (p.map f).support.Finite := by rw [PMF.support_map]; exact h.image f
  have hx (b : B) : (p.map f) b = ∑ a ∈ h.toFinset, if b = f a then p a else 0 := by
    rw [PMF.map_apply]
    apply tsum_eq_sum
    intro a ha
    simp [(p.apply_eq_zero_iff a).mpr (by simpa using ha)]
  rw [finite_expect hm,finite_expect h]
  have hc (b : B) (a : A) (_ : a ∈ h.toFinset) :
      (if b = f a then p a else 0) ≠ ⊤ := by split <;> simp [p.apply_ne_top]
  simp_rw [hx,ENNReal.toReal_sum (hc _),sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  rw [sum_eq_single_of_mem (f a) (by
    simp only [Set.Finite.mem_toFinset, PMF.mem_support_map_iff]
    exact ⟨a,by simpa using ha,rfl⟩)]
  · simp
  intro b _ hb
  simp [hb]

theorem lift_law {p : PMF A} (h : p.support.Finite) (visible : B → A)
    (witness : ∀ a ∈ p.support, ∃ b, visible b = a) :
    ∃ q : PMF B, q.support.Finite ∧ q.map visible = p ∧
      (∀ a ∈ q.support, visible a ∈ p.support) ∧
      ∀ g : A → ℝ, expect q (g ∘ visible) = expect p g := by
  obtain ⟨a,ha⟩ := p.support_nonempty
  obtain ⟨b,_⟩ := witness a ha
  let f := fun x => if hx : x ∈ p.support then (witness x hx).choose else b
  have he (x : A) (hx : x ∈ p.support) : visible (f x) = x := by
    simp only [f,dite_eq_left hx]
    exact (witness x hx).choose_spec
  have hmap : (p.map f).map visible = p := by
    rw [PMF.map_comp]
    conv_rhs => rw [← p.map_id]
    ext x
    rw [PMF.map_apply,PMF.map_apply]
    apply tsum_congr
    intro y
    by_cases hy : y ∈ p.support
    · simp [he y hy]
    simp [(p.apply_eq_zero_iff y).mpr hy]
  have hf : (p.map f).support.Finite := by rw [PMF.support_map]; exact h.image f
  refine ⟨p.map f,hf,hmap,?_,?_⟩
  · intro y hy
    rw [← hmap]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨y,hy,rfl⟩
  intro g
  rw [← expect_map hf visible g,hmap]


end Mettapedia.Combinatorics.WitnessRigidity.TreeTransport
