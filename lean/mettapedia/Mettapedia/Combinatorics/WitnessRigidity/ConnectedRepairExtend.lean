import Mettapedia.Combinatorics.WitnessRigidity.ConnectedRepairAdd

/-!
# A criterion for one legal insertion
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.ConnectedRepair
open Finset PathRepair
open scoped Classical
variable {n k b i r d L : ℕ} {x y z : Clock}
open JointTest LayerTransport DiagonalRepair ObservationLaw
variable {B : ℕ} {u v w : DiagonalRepair.State n}
variable {m : ℕ} {f g : World n → ℕ} {p q : World n → ℝ}


theorem signed_insert (hm : 0 < (m:ℝ)) (u : DiagonalRepair.State n)
    (f g : World n → ℕ) (l : Level n) (a : Bool) (t : Fin 3) :
    (m:ℝ) * change (insert m u f g).1 (insert m u f g).2 l a t =
      m * change u.1 u.2 l a t + ((f (l,a,t):ℝ) - g (l,a,t)) := by
  simp only [insert,change,mul_sub,scaled hm]
  ring

theorem encoded_flat (hm : 0 < (m:ℝ)) (he : Encodes m u x) : Flat u.1 u.2 := by
  intro l a t
  apply mul_left_cancel₀ hm.ne'
  cases a <;> simp only [Bool.false_eq_true,↓reduceIte,mul_neg,he l false 0,he l false t,he l true t]

theorem insert_step (hk : 0 < k) (hu : Legal k r u) (hv : Feasible k v)
    (hle : insert (entries n*k) u f g ≤ v)
    (he : Encodes (entries n*k) (insert (entries n*k) u f g) y)
    (hy : bill n y ≤ r) (hc : ∑ z, (f z + g z) ≤ B) :
    Edit k r B u (insert (entries n*k) u f g) := by
  have ht := two_shifts.mpr (encoded_flat (size n hk) he)
  refine ⟨hu,⟨⟨?_,?_,add_counts (size n hk) hu.1.fst,add_counts (size n hk) hu.1.snd,
    ht.1,ht.2⟩,by rw [he.price]; exact Nat.cast_le.mpr hy⟩,?_⟩
  · intro z
    refine ⟨(hu.1.left z).1.trans ?_,(hle.1 z).trans (hv.left z).2⟩
    exact le_add_of_nonneg_right (by positivity)
  · intro z
    refine ⟨(hu.1.right z).1.trans ?_,(hle.2 z).trans (hv.right z).2⟩
    exact le_add_of_nonneg_right (by positivity)
  rw [inserted_cost (size n hk)]
  exact Nat.cast_le.mpr hc

end Mettapedia.Combinatorics.WitnessRigidity.ConnectedRepair
