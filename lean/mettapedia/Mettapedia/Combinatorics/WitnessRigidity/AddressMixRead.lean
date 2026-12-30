import Mettapedia.Combinatorics.WitnessRigidity.AddressMixProject

/-!
# A Boolean test with many distinct residuals at every central layer
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AddressMix
open Finset CrossRead
open scoped Classical

noncomputable section

variable {I X : Type} [AddCommGroup X] {P : Finset I} {x y : Bits I}

variable {Y : Type} [Fintype I] [Fintype Y] {U : Finset Y} {C : Code I X}
variable {u : Y → Batch X} {d : ℕ} {a b : Bits Y}

def config (C : Code I X) (x : Bits I) (t : 𝔽 × Batch X) : View X :=
  ⟨C.data x, C.key x, lookup t.2 (C.key x), (sumBits (withParity C.weight) univ x).1 + t.1⟩

def good (C : Code I X) (u : Y → Batch X) (x : Bits I) (a : Bits Y) : Prop :=
  let v := config C x (sumBits (withParity u) univ a)
  v.parity = 0 ∧ value v.data v.offset = true

def test (C : Code I X) (u : Y → Batch X) (w : Bits (I ⊕ Y)) :=
  good C u (w ∘ Sum.inl) (w ∘ Sum.inr)

theorem split (C : Code I X) (u : Y → Batch X) (U : Finset Y)
    (x : Bits I) (a b : Bits Y) :
    good C u x (splice U a b) ↔
      (config C x (sumBits (withParity u) U a)).ok (sumBits (withParity u) Uᶜ b) := by
  simp only [good,config,join,Prod.fst_add,Prod.snd_add,View.ok,add_assoc,lookup_sum]

theorem even (h : test C u (Sum.elim x a)) :
    (∑ i, toField x i) + (∑ j, toField a j) = 0 := by
  rw [← check C.weight,← check u]
  exact h.1

variable [Module 𝔽 X] [Fintype X]

theorem complete (h : Balanced u d) (hd : 0 < d) (hu : 280*d ≤ Uᶜ.card)
    (C : Code I X) (x : Bits I) (a : Bits Y) :
    ∃ b, good C u x (splice U a b) := by
  obtain ⟨p,hp⟩ := (config C x (sumBits (withParity u) U a)).success
  obtain ⟨b,hb⟩ := h.fill hu hd p
  exact ⟨b,by rwa [split,hb]⟩

theorem response [Nontrivial X] (h : Balanced u d) (hd : 0 < d) (hu : 280*d ≤ Uᶜ.card)
    (hf : ∀ c, good C u x (splice U a c) ↔ good C u y (splice U b c)) :
    config C x (sumBits (withParity u) U a) = config C y (sumBits (withParity u) U b) := by
  apply View.identify
  intro p
  obtain ⟨c,rfl⟩ := h.fill hu hd p
  simpa only [split] using hf c

end

end Mettapedia.Combinatorics.WitnessRigidity.AddressMix
