import Mettapedia.GraphTheory.FourColor.GoertzelV24HexFaceRungType

/-!
# Exact facial length from a literal cyclic reading

A cyclic reading records the actual permutation step and distinct darts.
Its length is the actual orbit cardinality, not merely a return period.
-/

namespace Mettapedia.GraphTheory.FourColor.ExactFacialCycle

open GoertzelV24HexFaceRungType
open Fin.NatCast

theorem pow_cycle {D : Type*} {m : ℕ} [NeZero m]
    (f : Equiv.Perm D) (c : Fin m → D)
    (step : ∀ i, f (c i) = c (i + 1)) (n : ℕ) :
    (f ^ n) (c 0) = c (n : Fin m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, step]
    simp [Nat.cast_add]

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- A return of length `m` with `m` distinct darts has exactly that length. -/
theorem card_of_period_distinct (RS : RotationSystem V E) (d : RS.D)
    {m : ℕ} (hm : 0 < m) (period : (RS.phi ^ m) d = d)
    (distinct : Function.Injective (fun i : Fin m => (RS.phi ^ i.val) d)) :
    (RS.faceOrbit d).card = m := by
  have hc := faceOrbit_isCycleOn RS d
  have hd := RS.mem_faceOrbit_self d
  have positive : 0 < (RS.faceOrbit d).card := Finset.card_pos.mpr ⟨d, hd⟩
  have le := Nat.le_of_dvd hm ((hc.pow_apply_eq hd).mp period)
  have ge : m ≤ (RS.faceOrbit d).card := by
    by_contra h
    have lt : (RS.faceOrbit d).card < m := by omega
    have eq := distinct (a₁ := ⟨(RS.faceOrbit d).card, lt⟩) (a₂ := ⟨0, hm⟩)
      (by simpa using hc.pow_card_apply hd)
    have zero := congrArg Fin.val eq
    change (RS.faceOrbit d).card = 0 at zero
    omega
  omega

/-- A symbolic cycle with an exact step law is a complete facial cycle. -/
theorem card_of_cycle (RS : RotationSystem V E) {m : ℕ} [NeZero m]
    (c : Fin m → RS.D) (distinct : Function.Injective c)
    (step : ∀ i, RS.phi (c i) = c (i + 1)) :
    (RS.faceOrbit (c 0)).card = m := by
  apply card_of_period_distinct RS (c 0) (NeZero.pos m)
  · simpa using pow_cycle RS.phi c step m
  · intro i j eq
    apply distinct
    simpa only [pow_cycle RS.phi c step, Fin.cast_val_eq_self] using eq

/-- Every position of the same literal cycle has the same exact length. -/
theorem card_of_cycle_at (RS : RotationSystem V E) {m : ℕ} [NeZero m]
    (c : Fin m → RS.D) (distinct : Function.Injective c)
    (step : ∀ i, RS.phi (c i) = c (i + 1)) (p : Fin m) :
    (RS.faceOrbit (c p)).card = m := by
  simpa using card_of_cycle RS (fun i => c (i + p))
    (distinct.comp (Equiv.addRight p).injective)
    (fun i => by simpa [add_assoc, add_comm, add_left_comm] using step (i + p))

end Mettapedia.GraphTheory.FourColor.ExactFacialCycle
