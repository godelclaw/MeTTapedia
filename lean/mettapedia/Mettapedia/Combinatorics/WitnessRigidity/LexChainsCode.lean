import Mettapedia.Combinatorics.WitnessRigidity.LexChainsPacking

/-!
# Encoding a chain by ranked outcomes

Sort the points by one visiting section and then by rank. Conversely,
even unordered labels suffice to bound the number of observable replies.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LexChains
open Finset
open scoped Classical

variable {X Y A B : Type*} {I J : Type} {g : ℕ}

open InversionBatches

variable [PartialOrder X] [LinearOrder A] [Fintype X] [Fintype A]
  {r : X → A}

theorem Packing.bound {D : Finset X} (h : Packing D g) (hr : StrictMono r) :
    D.card ≤ volume r g 1 := by
  obtain ⟨p,hp,cmp⟩ := h
  exact LexChains.bound p hp fun x hx y hy e => eq_of_comparable hr (cmp x hx y hy e)

theorem System.maximum (h : System r) (g : ℕ) :
    ∃ D : Finset X, Packing D g ∧ D.card = volume r g 1 := by
  obtain ⟨p,hp⟩ := h.supply (Fin g)
  let D := points r p
  have pick : ∀ x ∈ D, ∃ i : Fin g, p i (r x) = x := by
    intro x hx
    obtain ⟨i,hi⟩ := (mem_filter.mp hx).2
    exact ⟨i,mem_visitors.mp hi⟩
  let phase := fun x => if hx : x ∈ D then ((pick x hx).choose).val else 0
  refine ⟨D, ⟨phase, fun x hx => ?_, fun x hx y hy e => ?_⟩, ?_⟩
  · simp only [phase, dite_eq_left hx]
    exact Fin.isLt _
  · simp only [phase, dite_eq_left hx, dite_eq_left hy] at e
    have pe : (pick y hy).choose = (pick x hx).choose := Fin.ext e.symm
    have mx := (pick x hx).choose_spec
    have my := (pick y hy).choose_spec
    rw [pe] at my
    rcases le_total (r x) (r y) with le | le
    · have hxy := hp.order (pick x hx).choose le
      rw [mx, my] at hxy
      exact .inl hxy
    · have hyx := hp.order (pick x hx).choose le
      rw [mx, my] at hyx
      exact .inr hyx
  · simpa only [Fintype.card_fin] using hp.attains

theorem System.code (h : System r) (g : ℕ) :
    ∃ c : Fin (volume r g 1) → X, Function.Injective c ∧ Phases (· ≤ ·) c g := by
  obtain ⟨D, pack, size⟩ := h.maximum g
  rw [← size]
  obtain ⟨c, inj, cert, _⟩ := pack.code
  exact ⟨c, inj, cert⟩

end Mettapedia.Combinatorics.WitnessRigidity.LexChains
