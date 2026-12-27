import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Module.BigOperators
import Mettapedia.Combinatorics.WitnessRigidity.SignedMarginalCoefficients

/-!
# A formula in terms of ordinary projections to individual scopes
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SignedMarginal
open Finset LocalDistribution
open scoped Classical

variable {V A M : Type*} [Fintype V] [DecidableEq V] [Fintype A] [AddCommGroup M]
variable {s t : Finset V} {a b d : V → A} {w : (V → A) → M}

noncomputable section

variable {F : Visible V} {p q : Data V A M}
variable {H : Visible V} {u v : (V → A) → M} {e : V → A}

def reset (d a : V → A) (s : Finset V) : V → A := fun i => if i ∈ s then a i else d i

omit [Fintype V] [Fintype A] in
theorem reset_agrees (d a : V → A) (s : Finset V) : Agrees s (reset d a s) a :=
  fun i hi => by simp [reset,hi]

omit [Fintype A] in
theorem reset_support (d a : V → A) (s : Finset V) :
    support d (reset d a s) ⊆ s := by
  intro i hi
  by_contra hn
  exact mem_support.mp hi (by simp [reset,hn])

def restrict (d : V → A) (s : Finset V) (w : (V → A) → M) (b : V → A) :=
  ∑ a ∈ univ with reset d a s = b, w a

theorem on_subset (hst : t ⊆ s) (d : V → A) (w : (V → A) → M) (a : V → A) :
    observe (restrict d s w) t a = observe w t a := by
  have he (b : V → A) : Agrees t (reset d b s) a ↔ Agrees t b a := by
    refine ⟨fun h i hi => ?_,fun h i hi => ?_⟩
    · exact (reset_agrees d b s i (hst hi)).symm.trans (h i hi)
    · exact (reset_agrees d b s i (hst hi)).trans (h i hi)
  have incl (b : V → A) (hb : b ∈ univ.filter (fun b => Agrees t b a)) :
      reset d b s ∈ univ.filter (fun b => Agrees t b a) :=
    mem_filter.mpr ⟨mem_univ _,(he b).mpr (mem_filter.mp hb).2⟩
  unfold observe restrict
  rw [← sum_fiberwise_of_maps_to (g := fun b => reset d b s) incl w]
  apply sum_congr rfl
  intro c hc
  apply sum_congr _ (fun _ _ => rfl)
  ext b
  simp only [mem_filter,mem_univ,true_and]
  exact ⟨fun h => ⟨(he b).mp (h.symm ▸ (mem_filter.mp hc).2),h⟩,And.right⟩

theorem reset_eq (d : V → A) (s : Finset V) (w : (V → A) → M) :
    restrict d s w = project d (principal s) w := by
  apply unique (lower_principal s)
  · exact fun _ h => on_subset h d w
  · intro a ha
    apply sum_eq_zero
    intro b hb
    have e := (mem_filter.mp hb).2
    exact (ha (e ▸ reset_support d b s)).elim

theorem formula (d : V → A) (F : Visible V) (w : (V → A) → M) :
    project d F w = ∑ s, coefficient F s • restrict d s w := by
  apply (coordinates d).injective
  simp_rw [map_sum,map_zsmul,reset_eq]
  funext a
  change zeta d _ a = _
  rw [Finset.sum_apply]
  have reduce (s : Finset V) :
      coefficient F s • zeta d (project d (principal s) w) a =
        if support d a ⊆ s then coefficient F s • zeta d w a else 0 := by
    rw [zeta_project]
    by_cases h : support d a ⊆ s <;> simp [principal,h]
  rw [zeta_project]
  simp only [Pi.smul_apply,coordinates,AddEquiv.coe_mk,Equiv.coe_fn_mk,reduce]
  rw [← sum_filter,← Finset.sum_smul]
  change _ = (∑ s ∈ supersets (support d a), coefficient F s) • _
  rw [upper_sum]
  split <;> simp

end

end Mettapedia.Combinatorics.WitnessRigidity.SignedMarginal
