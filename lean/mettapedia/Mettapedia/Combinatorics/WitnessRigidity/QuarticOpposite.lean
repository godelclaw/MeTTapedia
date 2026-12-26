import Mettapedia.Combinatorics.WitnessRigidity.LaurentPair
import Mettapedia.Combinatorics.WitnessRigidity.QuarticCover

/-!
# Four opposite-sign ties arranged in cyclic order

Positive, negative, positive, negative is the cyclic order. Each
tie singles out a unique projective direction outside its opposite
tie. If no other tie holds then the two tied entries are strictly
earlier than both other entries.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Laurent
open AddMonoidAlgebra Laurent.Cycle

namespace Split

variable {Γ I : Type*} [AddCommGroup Γ] [Fintype I] {c : I → Pol Γ}
  {a b s t : I}

def order (a b s t : I) : Fin 4 → I := ![a,s,b,t]

omit [Fintype I] in
theorem switch (h : Split c a b s t) : Split c b a s t :=
  ⟨h.pb,h.pa,h.ns,h.nt,h.ab.symm,h.st,fun i => by have := h.all i; tauto⟩

omit [Fintype I] in
theorem bijective (h : Split c a b s t) : Function.Bijective (order a b s t) := by
  constructor
  · intro i j
    have := h.ab
    have := h.st
    have := distinct h.pa h.ns
    have := distinct h.pa h.nt
    have := distinct h.pb h.ns
    have := distinct h.pb h.nt
    fin_cases i <;> fin_cases j <;> simp [order] <;> grind
  intro i
  rcases h.all i with rfl | rfl | rfl | rfl
  · exact ⟨0,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨3,rfl⟩

variable [LinearOrder Γ] [IsOrderedAddMonoid Γ]

theorem bottom (h : Split c a b s t) (law : Law c) {u : I → Γ}
    (sol : Solves c u) (tie : u b = u t) (off : u a ≠ u s) :
    u b ≤ u a ∧ u b ≤ u s := by
  let L := c a * X (u a-u b) + c s * X (u s-u b)
  have no (v : Γ) (neg : v < 0) : L.coeff v = 0 := by
    have e : L + c b + c t = 0 := h.formula sol tie
    have early (k) : (c k).coeff v = 0 := by
      rcases law.valid k with z | st
      · simp [z]
      exact st.2 _ neg
    have := congrArg (fun p : Pol Γ => p.coeff v) e
    simpa [early] using this
  rcases off.lt_or_gt with lt | gt
  · have st : Starts L (u a-u b) := (first (law.valid _) (law.valid _)
      h.pa.ne' (by simpa using lt : u a-u b < u s-u b)).1
    have lo := sub_nonneg.mp (le_of_not_gt fun neg => st.1 (no _ neg))
    exact ⟨lo,lo.trans lt.le⟩
  · have st : Starts L (u s-u b) := by
      unfold L
      rw [add_comm]
      exact (first (law.valid _) (law.valid _) h.ns.ne (by simpa using gt : u s-u b < u a-u b)).1
    have lo := sub_nonneg.mp (le_of_not_gt fun neg => st.1 (no _ neg))
    exact ⟨lo.trans gt.le,lo⟩

theorem strict (h : Split c a b s t) (law : Law c) {u : I → Γ}
    (sol : Solves c u) (i : Fin 4) (hit : Only (u ∘ order a b s t) i) :
    Strict (u ∘ order a b s t) i := by
  have b0 := h.switch.swap.bottom law sol
  have b1 := h.swap.bottom law sol
  have b2 := h.bottom law sol
  have b3 := h.switch.bottom law sol
  fin_cases i <;> simp [Only, Strict, Tie, order] at hit ⊢ <;> grind only

theorem ratios (h : Split c a b s t) (law : Law c) {u v : I → Γ}
    (x : Solves c u) (y : Solves c v) (tie : u b = u t) (off : u a ≠ u s)
    (tie' : v b = v t) (off' : v a ≠ v s) (j k : I) :
    u j - u k = v j - v k := by
  have e := h.outside law x y off off' tie tie'
  simpa only [sub_sub_sub_cancel_right] using congrArg₂ (· - ·) (e j) (e k)

theorem unique (h : Split c a b s t) (law : Law c) {u v : I → Γ}
    (x : Solves c u) (y : Solves c v) (i : Fin 4) (hit : Tie (u ∘ order a b s t) i)
    (off : ¬ Tie (u ∘ order a b s t) (i+2)) (hit' : Tie (v ∘ order a b s t) i)
    (off' : ¬ Tie (v ∘ order a b s t) (i+2)) (j k : Fin 4) :
    ratio (u ∘ order a b s t) j k = ratio (v ∘ order a b s t) j k := by
  let f := order a b s t
  change u (f j) - u (f k) = v (f j) - v (f k)
  fin_cases i <;> simp [Tie, order] at hit off hit' off'
  · exact h.switch.swap.ratios law x y hit off hit' off' _ _
  · exact h.swap.ratios law x y hit.symm (Ne.symm off) hit'.symm (Ne.symm off') _ _
  · exact h.ratios law x y hit off hit' off' _ _
  · exact h.switch.ratios law x y hit.symm (Ne.symm off) hit'.symm (Ne.symm off') _ _

end Split
end Mettapedia.Combinatorics.WitnessRigidity.Laurent
