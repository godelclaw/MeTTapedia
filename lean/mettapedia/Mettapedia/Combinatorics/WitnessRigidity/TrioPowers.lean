import Mettapedia.Combinatorics.WitnessRigidity.TrioExact

/-!
# Amplify the difference by independent repetition
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Trio
open Finset
open scoped Classical
open Jet Mass Tensor Minor

variable {Y : Type*} {f : Point 2 → Y}

variable {Z : Type*} {n k : ℕ}

theorem Exact.cross {u : Point n → Y} {v : Point k → Z} {a b : ℚ}
    (l : Exact u a) (r : Exact v b) : Exact (Tensor.cross u v) (a*b) := by
  refine ⟨l.1.refine _ Prod.fst (fun x t => by rw [cross_join]) b
    l.2.pos.le r.2.pos.le ?_,l.2.cross r.2⟩
  intro x
  obtain ⟨μ,p,d,c⟩ := r.1
  refine ⟨μ,p,?_,c⟩
  intro y
  refine le_trans ?_ (d y.2)
  apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => p i)
  intro w e
  change w ∈ cell (Tensor.cross u v ∘ join x) y at e
  have t := in_cell.mp e
  rw [Function.comp_apply,cross_join] at t
  change w ∈ cell v y.2
  exact in_cell.mpr (congrArg Prod.snd t)

universe u

def Block (Y : Type u) : ℕ → Type u
  | 0 => PUnit
  | r+1 => Block Y r × Y

def copies (f : Point 2 → Y) : (r : ℕ) → Point (2*r) → Block Y r
  | 0 => fun _ => PUnit.unit
  | r+1 => Tensor.cross (copies f r) f

theorem Exact.copies {a : ℚ} (e : Exact f a) (r : ℕ) :
    Exact (Trio.copies f r) (a^r) := by
  induction r with
  | zero =>
    rw [pow_zero]
    let g : Point 0 → Block Y 0 := Trio.copies f 0
    have t : #(univ.image g) = 1 := by
      rw [card_image_of_injective _ (fun _ _ _ => Subsingleton.elim _ _)]
      simp
    exact ⟨by simpa only [Shared,Supports,pow_zero] using Mass.start g,
      by simpa [t] using Bound.count g⟩
  | succ r ih =>
    rw [pow_succ]
    exact ih.cross e

theorem separation {g : Point 2 → Z} (s : #(univ.image f) = 7) (h : Flat f)
    (t : #(univ.image g) = 7) (l : ¬Flat g) :
    ∃ a b : ℚ, Exact (copies f 39) a ∧ Exact (copies g 39) b ∧ 4*a < b := by
  exact ⟨_,_,(line s h).copies 39,(triangle t l).copies 39,by norm_num⟩

end Mettapedia.Combinatorics.WitnessRigidity.Trio
