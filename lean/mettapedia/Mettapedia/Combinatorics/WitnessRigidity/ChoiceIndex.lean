import Mettapedia.Combinatorics.WitnessRigidity.ChoiceForest
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Pi

/-!
# Index coding with linear side information

Each receiver asks for a linear image of the source and already knows
another linear image. Receiver spaces may differ. The broadcaster sees
the entire source. This gives the full-source specialization of the
minrank principle for coded side information (Byrne and Calderini,
arXiv:1506.00785) and a description of *all* maximal feasible kernels.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Choice.Index
open LinearMap Module

variable {F V Z U : Type*} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup Z] [Module F Z] [AddCommGroup U] [Module F U]

/-- On linear data with full source support an arbitrary decoder can be
linearized, since the decoder's required action on the range is linear. -/
theorem factor {A : V →ₗ[F] Z} {B : V →ₗ[F] U} (h : ker A ≤ ker B) :
    ∃ C : Z →ₗ[F] U, ∀ x, C (A x) = B x := by
  let R := (ker A).liftQ B h ∘ₗ A.quotKerEquivRange.symm.toLinearMap
  obtain ⟨C,e⟩ := R.exists_extend
  refine ⟨C,fun x => ?_⟩
  have t := LinearMap.congr_fun e (A.quotKerEquivRange (Submodule.Quotient.mk x))
  simpa [R] using t

variable {I : Type*} {S T : I → Type*}
  [∀ i, AddCommGroup (S i)] [∀ i, Module F (S i)]
  [∀ i, AddCommGroup (T i)] [∀ i, Module F (T i)]
  (side : ∀ i, V →ₗ[F] S i) (want : ∀ i, V →ₗ[F] T i)

def conflicts : Set V := {v | ∃ i, side i v = 0 ∧ want i v ≠ 0}

def decodes (send : V →ₗ[F] Z) :=
  ∀ i, ∃ d : Z → S i → T i, ∀ v, d (send v) (side i v) = want i v

theorem decoder_iff (send : V →ₗ[F] Z) :
    decodes side want send ↔ Safe (conflicts side want) send.ker := by
  constructor
  · rintro h v ⟨i,s,n⟩ m
    obtain ⟨d,e⟩ := h i
    exact n (by rw [← e v,mem_ker.mp m,s,← map_zero send,← map_zero (side i),e,map_zero])
  · intro h i
    have le : ker (send.prod (side i)) ≤ ker (want i) := by
      rw [ker_prod]
      intro x hx
      exact mem_ker.mpr (Classical.byContradiction fun n => h x ⟨i,mem_ker.mp hx.2,n⟩ hx.1)
    obtain ⟨d,e⟩ := factor le
    exact ⟨fun z s => d (z,s),e⟩

def residual (correct : ∀ i, S i →ₗ[F] T i) : V →ₗ[F] (∀ i, T i) :=
  LinearMap.pi fun i => want i - (correct i).comp (side i)

theorem repair_iff (K : Submodule F V) :
    Safe (conflicts side want) K ↔ ∃ correct, K ≤ ker (residual side want correct) := by
  constructor
  · intro h
    have step (i : I) : ∃ c : S i →ₗ[F] T i, ∀ x : K, c (side i x) = want i x := by
      apply factor (A := (side i).comp K.subtype) (B := (want i).comp K.subtype)
      intro x e
      exact mem_ker.mpr (Classical.byContradiction fun n => h x ⟨i,mem_ker.mp e,n⟩ x.property)
    choose c hc using step
    refine ⟨c,fun x hx => mem_ker.mpr ?_⟩
    ext i
    exact sub_eq_zero.mpr (hc i ⟨x,hx⟩).symm
  · rintro ⟨c,le⟩ v ⟨i,s,n⟩ m
    have e : want i v - c i (side i v) = 0 := congrFun (mem_ker.mp (le m)) i
    exact n (by simpa [s] using e)

theorem residual_safe (c : ∀ i, S i →ₗ[F] T i) :
    Safe (conflicts side want) (residual side want c).ker :=
  (repair_iff side want _).mpr ⟨c,le_rfl⟩

theorem maximal_residual {K : Submodule F V} (h : Maximal (Safe (conflicts side want)) K) :
    ∃ c, K = ker (residual side want c) := by
  obtain ⟨c,le⟩ := (repair_iff side want K).mp h.1
  exact ⟨c,le_antisymm le (h.2 (residual_safe _ _ c) le)⟩

theorem minrank [FiniteDimensional F V] (n : ℕ) :
    (∃ K : Submodule F V, decodes side want K.mkQ ∧ finrank F (V ⧸ K) ≤ n) ↔
      ∃ c, finrank F (residual side want c).range ≤ n := by
  simp only [decoder_iff,Submodule.ker_mkQ]
  constructor
  · rintro ⟨K,s,b⟩
    obtain ⟨c,le⟩ := (repair_iff side want K).mp s
    refine ⟨c,?_⟩
    have a := K.finrank_quotient_add_finrank
    have e := (residual side want c).finrank_range_add_finrank_ker
    have g := Submodule.finrank_mono le
    omega
  · rintro ⟨c,b⟩
    refine ⟨_,residual_safe side want c,?_⟩
    exact (residual side want c).quotKerEquivRange.finrank_eq.le.trans b

end Mettapedia.Combinatorics.WitnessRigidity.Choice.Index
