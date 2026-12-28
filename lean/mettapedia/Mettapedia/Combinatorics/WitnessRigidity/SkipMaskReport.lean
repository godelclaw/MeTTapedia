import Mettapedia.Combinatorics.WitnessRigidity.SkipMaskCover

/-!
# Combining both tests over arbitrary choices of control states and blocks
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SkipMask
open Finset CrossMass CrossRead SkipLaw SkipTrace SkipEdge
open scoped Classical

variable {I B : Type*}

noncomputable section

variable {G : I → I → Prop} {x y z : Bits I} {i j : I} {U F : Finset I}
variable {b : Block I} {d : B → Block I} {a c : B} {w m : Bits I → ℝ} {P : Bits I → Prop}
variable {H K : Finset (I × I)} {p q : I × I} {O : Bits I → Finset I}
variable [Fintype I]
variable [Fintype B] {h r e : ℕ}
variable {ℓ : ℕ} {f : Mask (I × I)}
variable {Y : Type*} [Fintype Y]
variable {C : Type*} {pal : C → Finset (I × I)} {side : I → Bool}

abbrev Entry (I C : Type*) [Fintype I] :=
  (C × Index I) ⊕ (Bool × Index I × Index I × Index I)

abbrev Report (I B C : Type*) [Fintype I] := B × B × Entry I C

def Event (G : I → I → Prop) (side : I → Bool) (pal : C → Finset (I × I))
    (d : B → Block I) (ℓ : ℕ) (u : Report I B C) (x : Bits I) :=
  u.1 ≠ u.2.1 ∧ match u.2.2 with
    | .inl (k,r) => Good G (pal k) d u.1 u.2.1 r ℓ x
    | .inr (t,h,r,e) => loss r e + ℓ ≤ h ∧ StarCase G d u.1 u.2.1 side t h r e x

theorem event_small [Nonempty I] (hg : Correct G d) (hi : ∀ k, Induced G (pal k))
    (hs : Across G side) (hl : ∀ i j, G i j → G j i) (ℓ : ℕ) (u : Report I B C) :
    Small G (Event G side pal d ℓ u) ℓ := by
  obtain ⟨a,c,u⟩ := u
  by_cases hn : a = c
  · exact small_of_false _ _ (by simp [Event,hn])
  rcases u with ⟨k,r⟩|⟨t,h,r,e⟩
  · exact good_decay hg (hi k) hl (fun i h => hs _ _ h rfl) hn (r := r)
      (fun _ hx => hx.2)
  · by_cases he : loss r e + ℓ ≤ h.val
    · exact stars_decay hg hs hl hn (t := t) (fun _ hx => hx.2.2) he
    · exact small_of_false _ _ (by simp [Event,he])

theorem control_bound [Fintype C] [Nonempty I] {blocks : Y → B → Block I}
    (hg : ∀ y, Correct G (blocks y)) (hi : ∀ k, Induced G (pal k))
    (hs : Across G side) (hl : ∀ i j, G i j → G j i)
    (hd : ∀ i, (nb G i).card ≤ 100)
    (he : 9998 * Fintype.card I ≤ 100 * (arcs G).card)
    (hc : ∀ x, Legal G x → Typical G x →
      ∃ y u, Event G side pal (blocks y) ℓ u x) :
    growth^ℓ ≤ (200 * Fintype.card (Y × Report I B C) * factorCount I)^48 := by
  refine capacity (f := fun z : Y × Report I B C => Event G side pal (blocks z.1) ℓ z.2)
    hl (fun i h => hs _ _ h rfl) hd he (fun z => event_small (hg z.1) hi hs hl ℓ z.2) ?_
  intro x hx ht
  obtain ⟨y,u,hu⟩ := hc x hx ht
  exact ⟨(y,u),hu⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.SkipMask
