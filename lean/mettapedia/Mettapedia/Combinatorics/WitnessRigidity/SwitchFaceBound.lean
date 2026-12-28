import Mettapedia.Combinatorics.WitnessRigidity.SwitchFacePrice

/-!
# Counting answers supported away from both ends of the order
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SwitchFace
open Finset InversionBatches SharedNot
open scoped Classical

variable {X W L M R J : Type*}

noncomputable section

variable [Preorder X] [OrderBot X] [OrderTop X] {H : X → W → Prop} {S : Finset W}
    {w : W} {n : ℕ}

def interior (H : X → W → Prop) (S : Finset W) :=
  S.filter fun w => ¬ H ⊥ w ∧ ¬ H ⊤ w

theorem cost (H : X → W → Prop) (S : Finset W) :
    (∑ w ∈ S, price H w) = S.card + (interior H S).card := by
  have he (w : W) : price H w = 1 + (if ¬ H ⊥ w ∧ ¬ H ⊤ w then 1 else 0) := by
    unfold price
    by_cases h : H ⊥ w <;> by_cases he : H ⊤ w <;> simp [h,he]
  simp_rw [he,sum_add_distrib]
  simp [interior,sum_boole]

theorem bound (hc : ∀ w, Between (fun x => H x w)) (hs : Covers H S) :
    Nonempty (Schedule H (S.card + ((interior H S).card - 1))) := by
  by_cases hu : (interior H S).Nonempty
  · obtain ⟨w,hw⟩ := hu
    obtain ⟨hi,hp⟩ := mem_filter.mp hw
    apply upper hc hs hi
    rw [cost,price,ite_eq_right (not_or.mpr hp)]
    omega
  · rw [not_nonempty_iff_eq_empty.mp hu,card_empty,Nat.zero_sub,add_zero]
    apply cover_ends hc hs
    intro w hw
    by_contra h
    exact hu ⟨w,mem_filter.mpr ⟨hw,not_or.mp h⟩⟩

theorem select_cover [Fintype X] [Fintype J] {e : W → J → Bool} {P : Pool X}
    (hp : OrderReads P) (he : Code e) (hv : Verifies P e H 1) (hs : Covers H S)
    (hk : S.card + ((interior H S).card - 1) ≤ 2^n) : Selects P e H n := by
  obtain ⟨s⟩ := bound ((verify_iff hp he).mp hv) hs
  exact (select_iff hp he).mpr ⟨s.weaken hk⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.SwitchFace
