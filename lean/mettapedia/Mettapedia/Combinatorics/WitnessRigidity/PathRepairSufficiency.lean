import Mettapedia.Combinatorics.WitnessRigidity.PathRepairNecessity

/-!
# All three optima at once for any replication factor
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.PathRepair
open Finset
open scoped Classical
open JointTest LayerTransport DiagonalRepair ObservationLaw
variable {n m k b h : ℕ} {u v : DiagonalRepair.State n} {x y : Clock}
variable {p : ℕ → DiagonalRepair.State n}


def Small (k b : ℕ) (u : DiagonalRepair.State n) :=
  loss (entries n*k) u ≤ b ∧ ∀ z, discrepancy (entries n*k) u z ≤ 1

theorem small (hk : 0 < k) (hx : Accurate n b x) : Small k b (realize n k x) := by
  have he := reads n hk x
  refine ⟨by rw [he.price]; exact Nat.cast_le.mpr hx.1,?_⟩
  rintro (⟨i,a⟩ | ⟨l,t⟩)
  · rw [he.gap]
    exact_mod_cast hx.2 i.val i.isLt
  rw [he.ends]
  norm_num

theorem achieve (n : ℕ) (hk : 0 < k) :
    ∃ p : ℕ → DiagonalRepair.State n, Revision k (ticks n k) p ∧
      (∀ i < ticks n k, cost (entries n*k) (p i) (p (i+1)) = 6) ∧
      (∀ i ≤ ticks n k, Small k (radius n+1) (p i)) := by
  obtain ⟨q,hs,he,hm⟩ := traverse n hk
  refine ⟨fun i => realize n k (q i),⟨?_,?_,?_⟩,?_,?_⟩
  · simpa only [hs] using initial n hk
  · simpa only [he] using final n hk
  · exact fun i hi => Inside.valid (limits hs he hm hi) hk
  · exact fun i hi => (hm i hi).2.2.edits hk
  intro i hi
  apply small hk
  rcases hi.eq_or_lt with he'|hl
  · subst i
    rw [he]
    have ht (i) : drift (full k) i = 0 := by
      simp only [drift,full,finish,pow_succ]
      ring
    simp [Accurate,bill,ht]
  exact (hm i hl).1

end Mettapedia.Combinatorics.WitnessRigidity.PathRepair
