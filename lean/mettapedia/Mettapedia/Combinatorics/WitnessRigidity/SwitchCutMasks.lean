import Mettapedia.Combinatorics.WitnessRigidity.SwitchCutBlocks

/-!
# One matrix for all flattenings of a tensor

Each coordinate takes a symbol from a finite alphabet. After splitting
all coordinates between two observers, a partial word records both
the coordinate set and its symbols. The resulting coefficient matrix
is a direct sum over all splits, up to repeated and zero rows and columns.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SwitchCut
open Matrix Finset
open scoped Classical

variable {I A B E K : Type*}

abbrev Part (I E : Type*) := I → Option E

variable [DecidableEq I]

def mix (s : Finset I) (p q : I → E) (i : I) := if i ∈ s then p i else q i

def mask (s : Finset I) (p : I → E) : Part I E :=
  fun i => if i ∈ s then some (p i) else none

def cut (c : (I → E) → K) (s : Finset I) : Matrix (I → E) (I → E) K :=
  of fun p q => c (mix s p q)

variable [Fintype I]

def dom (u : Part I E) : Finset I := univ.filter fun i => (u i).isSome

theorem mask_dom (s : Finset I) (p : I → E) : dom (mask s p) = s := by
  ext i
  by_cases h : i ∈ s <;> simp [dom,mask,h]

theorem masks {s t r : Finset I} {x p q : I → E} :
    (mask r x = mask s p ∧ mask rᶜ x = mask tᶜ q) ↔
      r = s ∧ s = t ∧ x = mix s p q := by
  constructor
  · rintro ⟨l,h⟩
    have e : r = s := by simpa only [mask_dom] using congrArg dom l
    have g : r = t := by simpa only [mask_dom, compl_inj_iff] using congrArg dom h
    subst r
    subst t
    refine ⟨rfl,rfl,?_⟩
    funext i
    by_cases hi : i ∈ s
    · simpa [mask,hi,mix] using congrFun l i
    · simpa [mask,hi,mix] using congrFun h i
  · rintro ⟨rfl,rfl,rfl⟩
    constructor <;> funext i <;> by_cases hi : i ∈ r <;> simp [mask,mix,hi]

variable [Fintype E] [Field K]

noncomputable def coeff (c : (I → E) → K) : Matrix (Part I E) (Part I E) K :=
  of fun u v => ∑ s : Finset I, ∑ p : I → E,
    if mask s p = u ∧ mask sᶜ p = v then c p else 0

theorem blocks (c : (I → E) → K) :
    (coeff c).submatrix (fun x : (I → E) × Finset I => mask x.2 x.1)
      (fun y : (I → E) × Finset I => mask y.2ᶜ y.1) = blockDiagonal (cut c) := by
  ext ⟨p,s⟩ ⟨q,t⟩
  simp only [submatrix_apply, blockDiagonal_apply, coeff, of_apply, masks]
  by_cases e : s = t <;> simp [e, cut, ite_and]

theorem coeff_support (c : (I → E) → K) (u v : Part I E) (nz : coeff c u v ≠ 0) :
    ∃ (s : Finset I) (p : I → E), mask s p = u ∧ mask sᶜ p = v := by
  by_contra! h
  apply nz
  simp only [coeff,of_apply]
  refine sum_eq_zero fun s _ => sum_eq_zero fun p _ => ?_
  split
  · rename_i e
    exact (h s p e.1 e.2).elim
  · rfl

theorem coeff_rank (c : (I → E) → K) : (coeff c).rank = ∑ s, (cut c s).rank := by
  rw [← block_rank, ← blocks]
  symm
  apply sample
  · intro u v nz
    obtain ⟨s,p,l,_⟩ := coeff_support c u v nz
    exact ⟨(p,s),l⟩
  · intro u v nz
    obtain ⟨s,p,_,r⟩ := coeff_support c u v nz
    exact ⟨(p,s),r⟩

end Mettapedia.Combinatorics.WitnessRigidity.SwitchCut
