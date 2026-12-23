import Mettapedia.Combinatorics.WitnessRigidity.RationalTransportBalance
import Mettapedia.Combinatorics.WitnessRigidity.RationalTransportIncidence

/-!
# When every normalized common transfer is fixed, its component equations bound precision
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.RationalTransport
open Finset
open scoped Classical

open Matrix

variable {E Z I : Type*} [Fintype E] [Fintype Z] [Fintype I]

def Fixed (a b : E → Z) (u : I → E → ℝ) (L : Z → Prop) : Prop :=
  ∀ v, onLeft L v = 0 → (∀ i, Routes a b (u i) v) → v = 0

def ceiling (I Z : Type*) [Fintype I] [Fintype Z] :=
  min (Fintype.card I + 1) (Fintype.card Z) ^ Fintype.card Z

omit [Fintype E] [Fintype I] in
theorem component (L : Z → Prop) (f : I → Z → Z) (v : Z → ℝ) (i : I) (t : Z) :
    (realMatrix (incidence L f) *ᵥ v) (some (i,t)) = balance (f i) v t := by
  simp [mulVec,dotProduct,realMatrix,incidence,balance,ite_mul]

theorem precision {a b : E → Z} {u : I → E → ℝ} {L : Z → Prop} {w : Z → ℝ}
    (h : Fixed a b u L) (hl : onLeft L w = 1) (hw : ∀ i, net a b (u i) = w) :
    ∃ m : ℕ, 0 < m ∧ m ≤ ceiling I Z ∧ grid m w := by
  let f := fun i => label a b (u i)
  apply denom (incidence L f) w (fun r => if r = none then 1 else 0)
    _ _ (sparse L f) (binary L f)
  · funext r
    rcases r with _|⟨i,t⟩
    · simp [normal,hl]
    rw [component,← hw i]
    simpa [f] using (balance_zero (a := a) (b := b) (u := u i) (d := u i)
      (fun _ hz => hz) t)
  intro v hv
  apply h
  · rw [← normal L f,hv]
    rfl
  intro i
  rw [routes_iff]
  intro t
  exact (component L f v i t).symm.trans (congrFun hv _)

end Mettapedia.Combinatorics.WitnessRigidity.RationalTransport
