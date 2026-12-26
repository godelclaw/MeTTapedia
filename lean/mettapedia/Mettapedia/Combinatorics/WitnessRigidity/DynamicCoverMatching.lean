import Mettapedia.Combinatorics.WitnessRigidity.DynamicCoverSparse
import Mathlib.Data.Fin.Tuple.Basic

/-!
# A matching at each balanced cut

Only the bit for colour zero at each root is counted. As long as both
sides have at least 2m such bits, we can choose m disjoint paths. Each
cut can use its own matching.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.DynamicCover
namespace Network
open Finset Sum

variable {R B : Type*} {G : Network R B} {mask : Bits (R ⊕ B)} {m k : ℕ}

theorem cons_inj {b : B} {l : Fin k → B} {f : B → R}
    (inj : Function.Injective (f ∘ l)) (fresh : f b ∉ Set.range (f ∘ l)) :
    Function.Injective (f ∘ (Fin.cons b l : Fin (k+1) → B)) := by
  have eq : f ∘ (Fin.cons b l : Fin (k+1) → B) =
      (Fin.cons (f b) (f ∘ l) : Fin (k+1) → R) := by
    funext j
    cases j using Fin.cases <;> simp
  rw [eq]
  exact Fin.cons_injective_iff.mpr ⟨fresh, inj⟩

theorem unused [DecidableEq R] {s : Finset R} (size : 2*m ≤ s.card) (le : k ≤ m)
    (f : Fin k → R) : ∃ t ⊆ s, t.card = m ∧ ∀ x ∈ t, x ∉ Set.range f := by
  have small : (univ.image f).card ≤ k := card_image_le.trans_eq (by simp)
  have room : m ≤ (s \ univ.image f).card := (by omega : m ≤ s.card - (univ.image f).card).trans
    (le_card_sdiff _ _)
  obtain ⟨t, sub, card⟩ := exists_subset_card_eq room
  refine ⟨t, sub.trans sdiff_subset, card, ?_⟩
  rintro x hx ⟨j, rfl⟩
  exact (mem_sdiff.mp (sub hx)).2 (mem_image_of_mem f (mem_univ j))

variable [Fintype R] [DecidableEq R]

def chosen (mask : Bits (R ⊕ B)) : Finset R := univ.filter (fun v => marked mask v)

def Balanced (mask : Bits (R ⊕ B)) (m : ℕ) :=
  2*m ≤ (chosen mask).card ∧ 2*m ≤ (chosen mask)ᶜ.card

theorem matching_aux (connects : G.Connects m) (balanced : Balanced mask m)
    (le : k ≤ m) : Nonempty (G.Crossing mask k) := by
  induction k with
  | zero =>
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ k ih =>
    have h := (Nat.le_succ k).trans le
    obtain ⟨T⟩ := ih h
    obtain ⟨s, hs, ns, fresh⟩ := unused balanced.1 h (G.src ∘ T.arc)
    obtain ⟨t, ht, nt, free⟩ := unused balanced.2 h (G.dst ∘ T.arc)
    obtain ⟨b, hb, hb'⟩ := connects s t ns nt
    have fst : marked mask (G.src b) = true := (mem_filter.mp (hs hb)).2
    have snd : marked mask (G.dst b) = false := by simpa [chosen] using ht hb'
    refine ⟨Fin.cons b T.arc, cons_inj T.src_inj (fresh _ hb),
      cons_inj T.dst_inj (free _ hb'), ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using fst
      | succ j => simp [T.first]
    · intro i
      cases i using Fin.cases with
      | zero => simpa using snd
      | succ j => simp [T.last]

theorem matching (connects : G.Connects m) (balanced : Balanced mask m) :
    Nonempty (G.Crossing mask m) :=
  matching_aux connects balanced le_rfl

theorem part_bound (connects : G.Connects m) (balanced : Balanced mask m)
    (a : Bits (R ⊕ B)) :
    3^m * hits (fun x => Works G.edge mask a (G.paint x)) ≤
      Fintype.card (R → Colour) * 2^m := by
  obtain ⟨T⟩ := matching connects balanced
  exact T.small a

end Network
end Mettapedia.Combinatorics.WitnessRigidity.DynamicCover
