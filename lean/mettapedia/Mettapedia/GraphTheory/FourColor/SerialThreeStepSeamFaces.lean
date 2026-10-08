import Mettapedia.GraphTheory.FourColor.ZigzagTubeBoundaryArcs
import Mettapedia.GraphTheory.FourColor.ExactFacialCycle

/-!
# Six-dart faces created by a literal three-step seam

The right boundary arc of the first piece and the left boundary arc of the
second piece close into an internal face. Its six coordinates are distinct
and every dart is interior after sewing. No face-length assumption enters.
-/

namespace Mettapedia.GraphTheory.FourColor.ZigzagRing

open GoertzelV24OpenTangleComposition TwoSidedOpenTangleData
open SerialTangleSmallCutTransfer OpenTangleMarkedFace SerialTangleFaceTransfer
open ExactFacialCycle
open Fin.NatCast

noncomputable section
set_option backward.isDefEq.respectTransparency false
variable (k : ℕ) [NeZero k] {V W I J : Type}

abbrev SerialInterior := (I ⊕ J) ⊕ (Fin k ⊕ Fin k)

/-- Six literal interior coordinates, starting at the consumed right port. -/
def seamCycle (i : Fin k) (a c : J) (b d : I) : Fin 6 → SerialInterior k (I := I) (J := J) :=
  ![.inr (.inl i), .inl (.inr a), .inl (.inr c),
    .inr (.inr (i + 1)), .inl (.inl b), .inl (.inl d)]

theorem seamCycle_injective (i : Fin k) (a c : J) (b d : I)
    (ha : a ≠ c) (hb : b ≠ d) : Function.Injective (seamCycle k i a c b d) := by
  intro x y eq
  fin_cases x <;> fin_cases y <;> simp_all [seamCycle]

theorem seamCycle_step
    (T : TwoSidedOpenTangleData V I (Fin k) (Fin k))
    (U : TwoSidedOpenTangleData W J (Fin k) (Fin k))
    (i : Fin k) (a c : J) (b d : I)
    (ha : openPhi (asOpen U) (.inr (.inl i)) = .inl a)
    (hc : openPhi (asOpen U) (.inl a) = .inl c)
    (hr : openPhi (asOpen U) (.inl c) = .inr (.inl (i + 1)))
    (hb : openPhi (asOpen T) (.inr (.inr (i + 1))) = .inl b)
    (hd : openPhi (asOpen T) (.inl b) = .inl d)
    (hs : openPhi (asOpen T) (.inl d) = .inr (.inr i)) :
    ∀ x : Fin 6,
      openPhi (asOpen (T.serialCompose U (Equiv.refl _)))
        (.inl (seamCycle k i a c b d x)) =
          .inl (seamCycle k i a c b d (x + 1)) := by
  intro x
  rw [serial_phi]
  fin_cases x <;>
    simp [seamCycle, Equiv.permCongr_apply, before, swap, ha, hc, hr, hb, hd, hs,
      serialDartEquiv]

/-- A complete internal six-cycle, including exact period and distinctness. -/
structure InteriorSix (T : TwoSidedOpenTangleData V I (Fin k) (Fin k)) (root : I) : Prop where
  period : (openPhi (asOpen T) ^ 6) (.inl root) = .inl root
  distinct : Function.Injective
    (fun x : Fin 6 => (openPhi (asOpen T) ^ x.val) (.inl root))
  interior : ∀ x : Fin 6, ∃ d : I,
    (openPhi (asOpen T) ^ x.val) (.inl root) = .inl d

/-- Three steps on each sewn boundary force a genuine hexagonal seam face. -/
theorem serial_seam_six
    (T : TwoSidedOpenTangleData V I (Fin k) (Fin k))
    (U : TwoSidedOpenTangleData W J (Fin k) (Fin k))
    (hT : BoundaryThree k T) (hU : BoundaryThree k U) (i : Fin k) :
    InteriorSix k (T.serialCompose U (Equiv.refl _)) (.inr (.inl i)) := by
  obtain ⟨a, c, ha, hc, hr⟩ := hU (.inl i)
  obtain ⟨b, d, hb, hd, hs⟩ := hT (.inr (i + 1))
  have hs' : openPhi (asOpen T) (.inl d) = .inr (.inr i) := by
    simpa [boundaryNext] using hs
  have ha_ne : a ≠ c := by
    intro eq
    have := eq ▸ hc
    rw [hr] at this
    contradiction
  have hb_ne : b ≠ d := by
    intro eq
    have := eq ▸ hd
    rw [hs'] at this
    contradiction
  let cycle : Fin 6 → SerialInterior k (I := I) (J := J) ⊕ (Fin k ⊕ Fin k) :=
    fun x => Sum.inl (seamCycle k i a c b d x)
  have step := seamCycle_step k T U i a c b d ha hc hr hb hd hs'
  have powers (n : ℕ) :
      (openPhi (asOpen (T.serialCompose U (Equiv.refl _))) ^ n)
        (.inl (.inr (.inl i))) = cycle (n : Fin 6) :=
    pow_cycle _ cycle step n
  refine ⟨?_, ?_, ?_⟩
  · simpa [cycle, seamCycle] using powers 6
  · intro x y eq
    apply seamCycle_injective k i a c b d ha_ne hb_ne
    apply Sum.inl_injective
    simpa only [powers, Fin.cast_val_eq_self] using eq
  · intro x
    exact ⟨seamCycle k i a c b d x, by
      simpa only [Fin.cast_val_eq_self] using powers x.val⟩

end
end Mettapedia.GraphTheory.FourColor.ZigzagRing
