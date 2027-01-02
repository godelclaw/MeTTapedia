import Mettapedia.Combinatorics.WitnessRigidity.TightWeightsSupport

/-!
# Recovering one coefficient by specializing an assignment

For a matrix with fixed rows and otherwise independent variables, the
column choices of the free rows can be read simultaneously. A field
evaluation reads a coefficient even when it vanishes by cancellation.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.GenericCompletion
open Finset Matrix MvPolynomial PrimitiveRows
open scoped Classical

variable {r a : ℕ} {σ K J I : Type*}

open TightWeights

variable [Field K] {s : Finset (Fin r)} {M : Square r σ K}

abbrev Places (s : Finset (Fin r)) := ↥(sᶜ : Finset (Fin r)) ↪ Fin r

structure Reader (h : Terms M s) where
  read : Places s → σ → K
  own : ∀ u, eval (read u) (monomial (h.weight u) 1) = 1
  other : ∀ u v, u ≠ v → eval (read u) (monomial (h.weight v) 1) = 0

variable {h : Terms M s}

theorem Reader.inj (q : Reader h) : Function.Injective h.weight := by
  intro u v eq
  by_contra ne
  have one := q.own u
  rw [eq,q.other u v ne] at one
  exact zero_ne_one one

theorem Reader.scalar (q : Reader h) (u v : Places s) (b : K) :
    eval (q.read u) (monomial (h.weight v) b) =
      if u = v then b else 0 := by
  have eq : monomial (h.weight v) b = C b * monomial (h.weight v) 1 := by
    rw [C_mul_monomial,mul_one]
  rw [eq,map_mul,eval_C]
  by_cases same : u = v
  · subst v; simp [q.own]
  simp [same,q.other u v same]

theorem Reader.coefficient (q : Reader h) (u : Places s) :
    eval (q.read u) M.det = M.det.coeff (h.weight u) := by
  have sum := congrArg (eval (q.read u)) M.det.as_sum
  rw [map_sum] at sum
  rw [sum,Finset.sum_eq_single (h.weight u)]
  · simpa using q.scalar u u (M.det.coeff (h.weight u))
  · intro l hl ne
    obtain ⟨p,hp,_⟩ := h.realized hl
    have diff : u ≠ assign sᶜ p := fun e => ne (hp.symm.trans (congrArg h.weight e.symm))
    rw [← hp,q.scalar,ite_eq_right diff]
  · intro out
    simp [notMem_support_iff.mp out]

theorem Reader.support (q : Reader h) :
    M.det.support =
      (univ.filter (fun u => eval (q.read u) M.det ≠ 0)).image h.weight := by
  ext l
  constructor
  · intro hl
    obtain ⟨p,hp,_⟩ := h.realized hl
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,by rw [q.coefficient,hp]; exact mem_support_iff.mp hl⟩,hp⟩
  intro mem
  obtain ⟨u,hu,rfl⟩ := mem_image.mp mem
  rw [mem_support_iff,← q.coefficient]
  exact (mem_filter.mp hu).2

theorem Reader.count (q : Reader h) :
    M.det.support.card = (univ.filter (fun u => eval (q.read u) M.det ≠ 0)).card := by
  rw [q.support,card_image_of_injective _ q.inj]

end Mettapedia.Combinatorics.WitnessRigidity.GenericCompletion
