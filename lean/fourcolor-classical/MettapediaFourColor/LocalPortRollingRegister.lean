import MettapediaFourColor.LocalPortRollingInduction

/-!
# Exchanging a register of relative colours with the actual free sites
-/
namespace FourColor.Augment.Local.Port.Dual.Rolling
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts Moment
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

variable {W : Type} {H K G : SimpleGraph W} {p q : W → Ink} {P : (W → Ink) → Prop}
  {k d j : ℕ} [NeZero k] [NeZero j] {z : Fin k → W} {f : Fin d → W}
  {E : Patch k d} {u : Fin j → Site k d} {c : Fin d → Ink}

/-- The extra register stores the colours displaced by a restoration.
The reference colour stays at the same boundary site. -/
def trade (f : Fin d → W) (z : Fin k → W) (x : (W → Ink) × (Fin d → Ink)) :=
  (put f x.1 z x.2, fun i => x.1 (f i) + x.1 (z 0))

namespace Real
variable (R : Real E H K z f)
include R

theorem origin (i : Fin k) : put f p z c (z i) = p (z i) :=
  setFrom_off (fun l => R.away l i)

theorem location (i : Fin d) : put f p z c (f i) = c i + p (z 0) :=
  R.atSite (.inr i)

theorem involutive : Function.Involutive (trade f z) := by
  rintro ⟨p,c⟩
  apply Prod.ext
  · funext x
    change put f (put f p z c) z (fun i => p (f i) + p (z 0)) x = p x
    by_cases h : ∃ i, f i = x
    · obtain ⟨i,rfl⟩ := h
      rw [R.location, R.origin]
      exact (show ∀ x o : Ink, x+o+o = x by decide +kernel) _ _
    have off : ∀ i, f i ≠ x := fun i r => h ⟨i,r⟩
    simp only [put, setFrom_off off]
  funext i
  change put f p z c (f i) + put f p z c (z 0) = c i
  rw [R.location, R.origin]
  exact (show ∀ x o : Ink, x+o+o = x by decide +kernel) _ _

variable [Fintype W] [DecidableEq W]

theorem same_slice (st : Stable H P) (h : p ∈ slice H P) :
    put f p z c ∈ slice H P := by
  obtain ⟨good, mem⟩ := (Finset.mem_filter.mp h).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, vary st good mem (fun _ _ e => R.stays e)⟩
  intro x y e
  rw [R.stays e, R.stays e.symm]
  exact good e

theorem swap_sum (st : Stable H P) (l : (W → Ink) → ℤ) :
    ∑ p ∈ slice H P, ∑ c : Fin d → Ink, l (put f p z c) =
      4^d * ∑ p ∈ slice H P, l p := by
  let S := (slice H P) ×ˢ (Finset.univ : Finset (Fin d → Ink))
  have eq : ∑ x ∈ S, l (trade f z x).1 = ∑ x ∈ S, l x.1 := by
    have stays : ∀ x ∈ S, trade f z x ∈ S := by
      rintro ⟨p,c⟩ hp
      exact Finset.mem_product.mpr ⟨R.same_slice st (Finset.mem_product.mp hp).1,
        Finset.mem_univ _⟩
    exact Finset.sum_bij' (fun x _ => trade f z x) (fun x _ => trade f z x)
      stays stays (fun x _ => R.involutive x) (fun x _ => R.involutive x) (fun _ _ => rfl)
  have size : Fintype.card Ink = 4 := by decide +kernel
  simp only [S, Finset.sum_product, trade, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, size, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
    ← Finset.mul_sum] at eq
  exact eq

end Real

end
end FourColor.Augment.Local.Port.Dual.Rolling
