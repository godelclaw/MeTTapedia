import Mettapedia.Combinatorics.WitnessRigidity.SpliceThreshold
import Mettapedia.Combinatorics.WitnessRigidity.ServicePartitions

/-!
# Which adaptive products of partitions cover every input?
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Service
open Finset FiniteCoupling SpliceMasks
open scoped Classical BigOperators

noncomputable section


variable {X Z C : Type*} {n : ℕ} {R : C → X → Z → Prop} {M : (Fin n → Z) → Fin n → C}

/-- Every tuple of source indices occurs on some request. -/
def Crossed (R : C → X → Z → Prop) := ∀ a : C → Z, ∃ x, ∀ c, R c x (a c)

def adaptive (R : C → X → Z → Prop) (M : (Fin n → Z) → Fin n → C)
    (x : Fin n → X) (z : Fin n → Z) := ∀ i, R (M z i) (x i) (z i)

theorem adaptive_partitions (h : ∀ c, partitions (R c)) (hm : Resolves M) :
    partitions (adaptive R M) := by
  intro x
  choose p hp using fun i c => (h c (x i)).exists
  obtain ⟨z,hz,hu⟩ := hm p
  refine ⟨z,fun i => (hz i) ▸ hp i (M z i),fun y hy => hu y fun i => ?_⟩
  exact (h _ _).unique (hp i (M y i)) (hy i)

theorem adaptive_cover (h : ∀ c, partitions (R c)) (hc : Crossed R)
    (ha : ∀ x, ∃ z, adaptive R M x z) : Covers M := by
  intro p
  choose x hx using fun i => hc (p i)
  obtain ⟨z,hz⟩ := ha x
  exact ⟨z,fun i => (h _ _).unique (hx i (M z i)) (hz i)⟩

theorem adaptive_iff [Fintype C] [Fintype Z] [Nonempty C] (h : ∀ c, partitions (R c))
    (hc : Crossed R) :
    (∀ x, ∃ z, adaptive R M x z) ↔ Separated M :=
  ⟨fun ha => covers_iff.mp (adaptive_cover h hc ha),
    fun hs x => (adaptive_partitions h hs.resolves x).exists⟩

theorem load_adaptive [Fintype X] (R : C → X → Z → Prop)
    (M : (Fin n → Z) → Fin n → C) :
    loadAt (adaptive R M) = picked M (fun _ c => loadAt (R c)) := by
  funext z
  rw [load_sum]
  unfold picked
  simp_rw [load_sum]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro x _
  split
  · next h => exact (prod_eq_one fun i _ => by simp [h i]).symm
  · next h =>
      unfold adaptive at h
      push Not at h
      obtain ⟨i,hi⟩ := h
      exact (prod_eq_zero (mem_univ i) (by simp [hi])).symm

theorem load_joint [Fintype X] (R : X → Z → Prop) (n : ℕ) :
    loadAt (joint n R) = weight n (loadAt R) :=
  load_adaptive (fun _ : Unit => R) (fun (_ : Fin n → Z) _ => ())

theorem partitions.joint {S : X → Z → Prop} (h : partitions S) (n : ℕ) :
    partitions (Service.joint n S) :=
  adaptive_partitions (R := fun _ : Unit => S) (fun _ => h) fixed_resolves

end

end Mettapedia.Combinatorics.WitnessRigidity.Service
