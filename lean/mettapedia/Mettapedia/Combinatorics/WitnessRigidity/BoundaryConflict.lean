import Mettapedia.Combinatorics.WitnessRigidity.BoundarySubtract

/-!
# The incompatible signs at the common missing point

The obstruction applies to every signed table of intermediate weight
whose single-bit positive observations all have at most minimum size.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace BoundaryRank

open Filtration

universe u
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x T : Finset ι} {i j : ι} {b c : Bool}
  {m n r s t a : ℕ} {U V : Submodule F (Finset ι → F)}


open LayerClosure SignCode

theorem conflict {w : Finset ι → B} (d : Coherent.{u} f w)
    (e : ∀ x : SignCode.Live f, w x.val = target f x) (p : Pivot f Y)
    (big : 4 < 2^Y.card) (one : ∀ y ⊆ Y, y ≠ ∅ → (cell f Y y).card = 1)
    (lo : 2^Y.card < weight f) (hi : weight f < 2 * 2^Y.card) : False := by
  let g := completion f Y
  let h := f-g
  let x := chart f Y ∅
  obtain ⟨o,sz,neq⟩ := remainder p big one lo hi
  obtain ⟨a,b⟩ := completion_matches d e p big one
  have zero : f x = 0 := not_ne_iff.mp (fun v => neq (b v))
  have nx : h x ≠ 0 := sub_ne_zero.mpr neq
  have opposite : h x = -g x := by simp [h,zero]
  obtain ⟨T,q,sz'⟩ := pivot_exact o (weight_pos.mpr ⟨x,nx⟩) (by omega)
  change Pivot h T at q
  have eq : weight h = 2^T.card := by rwa [sz']
  have lg : 4 < 2^T.card := by rwa [sz']
  let r := restrictTo T x
  have t : chart h T r = x := chart_right q nx (single_min q eq inter_subset_right)
  have hits (z : Finset T) : h (chart h T z) = phase (face h T ∅) z :=
    chart_phase q (single_min q eq (embed_subset T z))
  have ok (z) (ne : z ≠ r) : f (chart h T z) = phase (face h T ∅) z := by
    have l : chart h T z ≠ x := fun v => ne (chart_inj q (v.trans t.symm))
    have v : g (chart h T z) = 0 := by
      by_contra ng
      exact phase_ne q.detects z ((hits z).symm.trans (sub_eq_zero.mpr (agrees_off p one ng l)))
    rw [← hits]
    simp [h,v]
  have z := forced d e q lg (chart_read q lg (fun _ s _ => single_min q eq s)) r ok
  rw [← hits,t,opposite] at z
  have ng : g x ≠ 0 := fun u => nx (by rw [opposite,u,neg_zero])
  exact (show ∀ v : F, v ≠ 0 → signBit v ≠ signBit (-v) by decide) _ ng (a.symm.trans z)

theorem sparse_gap (o : Vanishes f (n+1)) (big : 2 ≤ n) (s : SparseOnes f n)
    (signs : Checks (library f) (target f)) (lo : 2^(n+1) < weight f) :
    2 * 2^(n+1) ≤ weight f := by
  by_contra! hi
  obtain ⟨Y,p,t⟩ := pivot_exact o (by omega) hi
  obtain ⟨w,e,d⟩ := coherent_extension.{u} (checks_iff.mp signs)
  have b := Nat.pow_lt_pow_right (by decide : 1 < 2) (show 2 < Y.card by omega)
  exact conflict d e p b (fun _ => single_at p (by rw [t,Nat.add_sub_cancel]; exact s))
    (by rwa [t]) (by rwa [t])

end BoundaryRank
end Mettapedia.Combinatorics.WitnessRigidity
