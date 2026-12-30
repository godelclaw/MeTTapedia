import Mettapedia.Combinatorics.WitnessRigidity.AddressMixWidth

/-!
# Recovering an address and parity from an arbitrary large part of a word
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AddressMix
open Finset CrossRead
open scoped Classical

noncomputable section

variable {V W : Type} [AddCommGroup V] [Module 𝔽 V] [AddCommGroup W] [Module 𝔽 W]
variable {Y : Type} {d : ℕ} {u : Y → V}

variable {U : Finset Y}

def sumBits (u : Y → V) (U : Finset Y) (x : Bits Y) :=
  ∑ j ∈ U, if x j then u j else 0

def toField (x : Bits Y) (j : Y) : 𝔽 := if x j then 1 else 0

def toBits (x : Y → 𝔽) (j : Y) := decide (x j = 1)

theorem left (x : Bits Y) : toBits (toField x) = x := by
  funext j
  unfold toBits toField
  cases x j <;> decide

theorem right (x : Y → 𝔽) : toField (toBits x) = x := by
  funext j
  unfold toBits toField
  exact (show ∀ t : 𝔽, (if decide (t = 1) then (1:𝔽) else 0) = t by decide) _

theorem evaluate (u : Y → V) (U : Finset Y) (x : Bits Y) :
    combine u U (toField x) = sumBits u U x := by
  change (∑ i ∈ U, toField x i • u i) = _
  apply sum_congr rfl
  intro i _
  unfold toField
  cases x i <;> simp

theorem map_sum (p : V →ₗ[𝔽] W) (x : Bits Y) :
    p (sumBits u U x) = sumBits (p ∘ u) U x := by
  unfold sumBits
  rw [_root_.map_sum]
  apply sum_congr rfl
  intro i _
  cases x i <;> simp

variable [Fintype Y]

theorem Balanced.fill (h : Balanced u d) [Fintype V] (hu : 280*d ≤ U.card) (hd : 0 < d)
    (v : 𝔽 × V) : ∃ x, sumBits (withParity u) U x = v := by
  obtain ⟨x,hx⟩ := h.onto hu hd v
  exact ⟨toBits x,by rwa [← evaluate,right]⟩

theorem Balanced.bound (h : Balanced u d) [Fintype V] (hu : 175*d ≤ U.card)
    (S : Finset (Bits Y))
    (hf : ∀ x ∈ S, ∀ y ∈ S, sumBits u U x = sumBits u U y) :
    S.card * Fintype.card V ≤ 2 * 2^Fintype.card Y := by
  have hh : ∀ x ∈ S.image toField, ∀ y ∈ S.image toField, combine u U x = combine u U y := by
    intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    rw [evaluate,evaluate,hf _ ha _ hb]
  have he := h.count hu _ hh
  have hi : Function.Injective (toField (Y := Y)) := Function.LeftInverse.injective left
  rwa [card_image_of_injective _ hi,Fintype.card_fun,show Fintype.card 𝔽 = 2 from ZMod.card _] at he

end

end Mettapedia.Combinatorics.WitnessRigidity.AddressMix
