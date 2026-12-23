import Mettapedia.Combinatorics.WitnessRigidity.RationalTransportEstimate
import Mettapedia.Combinatorics.WitnessRigidity.RationalTransportClear

/-!
# Small common denominators from sparse integer equations
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.RationalTransport
open Finset
open scoped Classical

open Matrix

variable {R U : Type*} [Fintype R] [Fintype U]

def grid {T : Type*} (m : ℕ) (u : T → ℝ) : Prop :=
  ∀ i, ∃ a : ℤ, (m:ℝ) * u i = a

theorem denom (A : Matrix R U ℤ) (x : U → ℝ) (b : R → ℤ)
    (hx : realMatrix A *ᵥ x = fun i => (b i : ℝ))
    (h : ∀ v, realMatrix A *ᵥ v = 0 → v = 0)
    {K : ℕ} (hK : ∀ i, ∑ j, |A j i| ≤ K) (he : ∀ j i, |A j i| ≤ 1) :
    ∃ m : ℕ, 0 < m ∧ m ≤ min K (Fintype.card U) ^ Fintype.card U ∧ grid m x := by
  have hi : Function.Injective (realMatrix A).mulVec := by
    intro u v huv
    exact sub_eq_zero.mp (h _ (by rw [mulVec_sub,huv,sub_self]))
  obtain ⟨f,hf,hn⟩ := minor _ hi
  let B := A.submatrix f id
  have hd : B.det ≠ 0 := by
    intro hh
    apply hn
    change ((Int.castRingHom ℝ).mapMatrix B).det = 0
    rw [← RingHom.map_det,hh,map_zero]
  have hb : realMatrix B *ᵥ x = fun i => ((b ∘ f) i : ℝ) := funext fun i => congrFun hx (f i)
  refine ⟨_,Int.natAbs_pos.mpr hd,?_,clear B x (b ∘ f) hb⟩
  rw [min_def]
  split
  · exact height A hK f hf
  have hh (i : U) : ∑ j, |B j i| ≤ (Fintype.card U : ℤ) := by
    simpa [B] using sum_le_sum (s := univ) (fun j _ => he (f j) i)
  exact height B hh id Function.injective_id

end Mettapedia.Combinatorics.WitnessRigidity.RationalTransport
