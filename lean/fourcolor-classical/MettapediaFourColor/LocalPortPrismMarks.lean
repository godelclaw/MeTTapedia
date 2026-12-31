import MettapediaFourColor.LocalPortPrismLift

/-!
# An arbitrary even set of marked boundary vertices

Select the gaps from the first to the second mark, then from the
third to the fourth, and so on. Intermediate vertices cancel.
The same prefix_word calculation works for the XOR and for an ordered
list of involutions in any group.
-/
namespace FourColor.Augment.Local.Port.Dual.Prism
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {H : SimpleGraph W} {p q r : W → Ink} {n : ℕ} [NeZero n]
  {z : Fin n → W} {i j b c d e f : Fin n} {a : Ink}
variable {G : Type*} [Group G]

def flagged (t : ℕ → Bool) (x : ℕ → Ink) (k : ℕ) :=
  ((List.range k).filter t).map x

def labels (t : Fin n → Bool) (w : Word n) := flagged (reel t) (reel w) n

def odd (t : ℕ → Bool) (k : ℕ) := decide (((List.range k).filter t).length % 2 = 1)

def lanes (t : Fin n → Bool) := fun i : Fin n => odd (reel t) (i.val+1)

theorem odd_step (t : ℕ → Bool) (k : ℕ) :
    odd t (k+1) = if t k then !(odd t k) else odd t k := by
  cases h : t k
  · simp [odd,List.range_succ,h]
  apply Bool.eq_iff_iff.mpr
  simp [odd,List.range_succ,h]
  omega

theorem flag_step (t : ℕ → Bool) (x : ℕ → Ink) (k : ℕ) :
    flagged t x (k+1) = flagged t x k ++ (if t k then [x k] else []) := by
  cases h : t k <;> simp [flagged,List.range_succ,h]

theorem prefix_word (F : Ink → G) (invol : ∀ a, (F a)⁻¹ = F a)
    (t : Fin n → Bool) (x : ℕ → Ink) (k : ℕ) (kn : k ≤ n) :
    word F (reel (lanes t)) x 0 k =
      ((flagged (reel t) x k).map F).prod * (if odd (reel t) k then F (x k) else 1) := by
  induction k with
  | zero => simp [word,odd,flagged]
  | succ k ih =>
    have pick : reel (lanes t) k = odd (reel t) (k+1) := by
      unfold reel lanes
      rw [Fin.natCast_eq_mk kn]
      rfl
    have cancel (a : Ink) : F a * F a = 1 := by
      simpa only [invol a] using inv_mul_cancel (F a)
    rw [word.cut _ _ _ (Nat.zero_le k) (Nat.le_succ k),word.one,pick,ih (by omega),
      flag_step,odd_step]
    cases h : reel t k <;> cases u : odd (reel t) k <;>
      simp only [piece,↓reduceIte,Bool.false_eq_true,Bool.not_false,Bool.not_true,
        List.map_append,List.map_nil,List.prod_append,List.prod_nil,List.map_cons,List.prod_cons,
        mul_one,invol,mul_assoc]
    rw [← mul_assoc (F (x k)),cancel,one_mul]

theorem selected (F : Ink → G) (invol : ∀ a, (F a)⁻¹ = F a)
    (t : Fin n → Bool) (w : Word n) (even : (labels t w).length % 2 = 0) :
    ordered F (lanes t) w = ((labels t w).map F).prod := by
  have off : odd (reel t) n = false := by
    simp only [labels,flagged,List.length_map] at even
    simp [odd,even]
  rw [ordered,prefix_word F invol _ _ _ le_rfl,off]
  simp [labels]

theorem selected_sum (t : Fin n → Bool) (z : Fin n → W) (p : W → Ink)
    (even : (labels t (p ∘ z)).length % 2 = 0) :
    total (lanes t) (gap z p) = (labels t (p ∘ z)).sum := by
  have invol : ∀ x : Ink, (Multiplicative.ofAdd x)⁻¹ = Multiplicative.ofAdd x := by
    intro x
    exact inv_eq_of_mul_eq_one_right (show Multiplicative.ofAdd x * Multiplicative.ofAdd x = 1 from
      (show ∀ x : Ink, x+x = 0 by decide +kernel) x)
  have h := congrArg Multiplicative.toAdd (selected Multiplicative.ofAdd invol t (p ∘ z) even)
  simp only [ordered,word,Nat.sub_zero,piece,invol,← List.range_eq_range'] at h
  let f (k : ℕ) := if reel (lanes t) k then reel (p ∘ z) k + reel (p ∘ z) (k+1) else 0
  have eq : ((List.range n).map f).sum = (labels t (p ∘ z)).sum := by
    simpa [f,Function.comp_def,apply_ite] using h
  rw [← eq,← List.sum_toFinset f List.nodup_range,List.toFinset_range,← Fin.sum_univ_eq_sum_range]
  simp only [reel_at,reel_after,Function.comp_apply,total,gap]

end
end FourColor.Augment.Local.Port.Dual.Prism
