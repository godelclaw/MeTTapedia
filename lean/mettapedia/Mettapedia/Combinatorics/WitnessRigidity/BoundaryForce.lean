import Mettapedia.Combinatorics.WitnessRigidity.BoundaryCompletion

/-!
# A coherent parity assignment must agree at the missing point

The full signed cube determines its own sign at every vertex, even
if the observed table has one missing or corrupted vertex.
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

def signBit (a : F) : B := if a = 1 then 0 else 1

theorem phase_bit {I : Type*} [Fintype I] [DecidableEq I] {a : F} (nz : a ≠ 0) :
    LinearForm (fun z : Finset I => signBit (phase a z)) := by
  have eq : (fun z : Finset I => signBit (phase a z)) = fun z => signBit a + parity z := by
    funext z
    rw [← parity_sign (by decide : (2:F) ≠ 0)]
    exact (show ∀ x y : F, x ≠ 0 → y ≠ 0 → signBit (x*y) = signBit x + signBit y by decide)
      _ _ nz (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  rw [eq]
  exact (LinearForm.const _).add (LinearForm.sum (U := univ) (u := bit B) (fun i _ => LinearForm.bit ..))

theorem forced {w : Finset ι → B} (d : Coherent.{u} g w)
    (e : ∀ x : SignCode.Live g, w x.val = target g x) (p : Pivot f Y)
    (big : 4 < 2^Y.card) (a : AffineBits F (chart f Y)) (y : Finset Y)
    (ok : ∀ z, z ≠ y → g (chart f Y z) = phase (face f Y ∅) z) :
    w (chart f Y y) = signBit (phase (face f Y ∅) y) := by
  have c (z) (ne : z ≠ y) : g (chart f Y z) ≠ 0 ∧
      signBit (g (chart f Y z)) = signBit (phase (face f Y ∅) z) := by
    rw [ok z ne]
    exact ⟨phase_ne p.detects z,rfl⟩
  have t : Predicts g (chart f Y) (fun z => signBit (phase (face f Y ∅) z)) := by
    refine ⟨a,phase_bit p.detects,?_⟩
    rw [Fintype.card_coe]
    refine lt_of_le_of_lt (Nat.mul_le_mul_left 2 (show _ ≤ ({y} : Finset _).card from
      card_le_card ?_)) (by simp; omega)
    intro z hz
    refine mem_singleton.mpr (by_contra fun ne => ?_)
    exact (mem_filter.mp hz).2.elim (c z ne).1 (fun v => v (c z ne).2)
  have size : 4 * (univ.filter fun z => g (chart f Y z) = 0).card < 2^Fintype.card Y := by
    rw [Fintype.card_coe]
    refine lt_of_le_of_lt (Nat.mul_le_mul_left 4 (show _ ≤ ({y} : Finset _).card from
      card_le_card ?_)) (by simpa using big)
    exact fun z hz => mem_singleton.mpr (by_contra fun ne => (c z ne).1 (mem_filter.mp hz).2)
  exact t.forced d e (dense_safe a size) y

theorem completion_matches {w : Finset ι → B} (d : Coherent.{u} f w)
    (e : ∀ x : SignCode.Live f, w x.val = target f x) (p : Pivot f Y)
    (big : 4 < 2^Y.card) (one : ∀ y ⊆ Y, y ≠ ∅ → (cell f Y y).card = 1) :
    w (chart f Y ∅) = signBit (completion f Y (chart f Y ∅)) ∧
    (f (chart f Y ∅) ≠ 0 → f (chart f Y ∅) = completion f Y (chart f Y ∅)) := by
  have m := forced d e p big (chart_read p big one) ∅ (fun z ne =>
    chart_phase p (one _ (embed_subset Y z) (by simpa [embed] using ne)))
  rw [complete_hit p]
  refine ⟨m,fun live => ?_⟩
  exact ((ternary f).injective ⟨_,live⟩ _ (ternary (phase (face f Y ∅)) _
    (phase_ne p.detects ∅)) (m.symm.trans (e ⟨_,live⟩))).symm

end BoundaryRank
end Mettapedia.Combinatorics.WitnessRigidity
