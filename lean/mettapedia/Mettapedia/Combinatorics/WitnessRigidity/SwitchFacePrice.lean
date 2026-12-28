import Mettapedia.Combinatorics.WitnessRigidity.SwitchFacePeak

/-!
# An upper bound from any cover, priced according to the endpoint labels
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SwitchFace
open Finset InversionBatches SharedNot
open scoped Classical

variable {X W L M R J : Type*}

noncomputable section

variable [Preorder X] [OrderBot X] [OrderTop X] {H : X → W → Prop} {S : Finset W}
    {w : W} {n : ℕ}

def price (H : X → W → Prop) (w : W) :=
  if H ⊥ w ∨ H ⊤ w then 1 else 2

def Covers (H : X → W → Prop) (S : Finset W) := ∀ x, ∃ w ∈ S, H x w

theorem priced (hc : ∀ w, Between (fun x => H x w)) (w : W) :
    Nonempty (Status (fun x => H x w) (price H w)) := by
  by_cases hu : H ⊥ w
  · rw [price,ite_eq_left (Or.inl hu)]
    exact ⟨Status.down (fun _ _ le => hc w bot_le le hu)⟩
  by_cases hv : H ⊤ w
  · rw [price,ite_eq_left (Or.inr hv)]
    exact ⟨Status.up (fun _ _ le h => hc w le le_top h hv)⟩
  rw [price,ite_eq_right (not_or.mpr ⟨hu,hv⟩)]
  exact ⟨Status.convex (hc w)⟩

theorem upper (hc : ∀ w, Between (fun x => H x w)) (hs : Covers H S) (hw : w ∈ S)
    (h : 1 + (∑ i ∈ S, price H i) ≤ n + price H w) : Nonempty (Schedule H n) := by
  obtain ⟨s⟩ := priority H w (S.erase w) (price H) (fun i _ => priced hc i)
  rw [insert_erase hw] at s
  rw [← add_sum_erase _ _ hw] at h
  exact ⟨(s.total hs).weaken (by omega)⟩

theorem cover_ends (hc : ∀ w, Between (fun x => H x w)) (hs : Covers H S)
    (he : ∀ w ∈ S, H ⊥ w ∨ H ⊤ w) : Nonempty (Schedule H S.card) := by
  have hh : (∑ i ∈ S, price H i) = S.card := by
    refine (sum_congr rfl (g := fun _ => 1) (fun i hi => ?_)).trans (by simp)
    exact ite_eq_left (he i hi)
  obtain ⟨w,hw,_⟩ := hs ⊥
  apply upper hc hs hw
  rw [hh,price,ite_eq_left (he w hw),add_comm]

end

end Mettapedia.Combinatorics.WitnessRigidity.SwitchFace
