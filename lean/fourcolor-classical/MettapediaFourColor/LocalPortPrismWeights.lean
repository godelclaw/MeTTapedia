import MettapediaFourColor.LocalPortPrismWindow
import MettapediaFourColor.LocalPortMomentStar

/-!
# An opening from a nonzero marked sum

Charge one per target and two per other position. In a full word
with no unique target each colour costs at least two. At budget
eight all four costs must equal two, which forces the marked sum
to vanish.
-/
namespace FourColor.Augment.Local.Port.Dual.Prism
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {H : SimpleGraph W} {p q r : W → Ink} {n : ℕ} [NeZero n]
  {z : Fin n → W} {i j b c d e f : Fin n} {a : Ink}
open Moment

def cost (t : Fin n → Bool) (i : Fin n) : ℕ := if t i then 1 else 2

def Only (w : Word n) (i : Fin n) := ∀ j, w j = w i → j = i

theorem marks_sum (t : Fin n → Bool) (w : Word n) :
    (labels t w).sum = ∑ i, cost t i • w i := by
  let f (k : ℕ) := if reel t k then reel w k else (0 : Ink)
  have pick (l : List ℕ) : ((l.filter (reel t)).map (reel w)).sum = (l.map f).sum := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      cases h : reel t x <;> simp [h,ih,f]
  rw [labels,flagged,pick,← List.sum_toFinset f List.nodup_range,
    List.toFinset_range,← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold cost
  rw [reel_at,reel_at]
  cases h : t i
  · simp [two_smul,show ∀ x : Ink, x+x = 0 by decide +kernel]
  simp

theorem target {t : Fin n → Bool} {w : Word n} (all : Moment.Full w)
    (budget : ∑ i, cost t i ≤ 8) (nz : (labels t w).sum ≠ 0) :
    ∃ i, t i = true ∧ Only w i := by
  by_contra! no
  let bill (x : Ink) (i : Fin n) := if w i = x then cost t i else 0
  let pay (x : Ink) := ∑ i, bill x i
  have two (x) : 2 ≤ pay x := by
    obtain ⟨i,rfl⟩ := all x
    by_cases inT : t i = true
    · have again := no i inT
      unfold Only at again
      push Not at again
      obtain ⟨j,same,off⟩ := again
      have sub : ∑ k ∈ ({j,i} : Finset _), bill (w i) k ≤ pay (w i) :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      rw [Finset.sum_pair off] at sub
      apply le_trans _ sub
      cases h : t j <;> simp [bill,cost,same,inT,h]
    have sub : bill (w i) i ≤ pay (w i) :=
      Finset.single_le_sum (f := bill (w i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    simpa [bill,cost,inT] using sub
  have upper : ∑ x, pay x ≤ 8 := by
    unfold pay
    rw [Finset.sum_comm]
    simpa [bill] using budget
  have every (x) : pay x = 2 := by
    by_contra diff
    have big : (∑ _ : Ink, 2 : ℕ) < ∑ x, pay x :=
      Finset.sum_lt_sum (fun y _ => two y)
        ⟨x,Finset.mem_univ _,lt_of_le_of_ne (two x) (Ne.symm diff)⟩
    rw [Finset.sum_const,Finset.card_univ,show Fintype.card Ink = 4 by decide] at big
    simp only [smul_eq_mul] at big
    omega
  have link : (∑ x, pay x • x) = ∑ i, cost t i • w i := by
    unfold pay
    simp_rw [Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [bill,ite_smul]
  apply nz
  rw [marks_sum,← link]
  simp [every,two_smul,show ∀ x : Ink, x+x = 0 by decide +kernel]

omit [NeZero n] in
theorem budget {k : ℕ} (kn : k ≤ n) : ∑ i, cost (first n k) i = 2*n-k := by
  suffices (∑ i, cost (first n k) i) + k = 2*n by omega
  have amount : k = ∑ i : Fin n, if i.val < k then 1 else (0 : ℕ) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then 1 else (0 : ℕ)),
      ← Finset.sum_filter]
    have eq : (Finset.range n).filter (· < k) = Finset.range k := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_range]
      omega
    simp [eq]
  calc
    _ = ∑ i : Fin n, (cost (first n k) i + if i.val < k then 1 else (0 : ℕ)) :=
      by rw [Finset.sum_add_distrib,← amount]
    _ = ∑ _ : Fin n, (2 : ℕ) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases it : i.val < k <;> simp [cost,first,it]
    _ = _ := by simp [Nat.mul_comm]

end
end FourColor.Augment.Local.Port.Dual.Prism
