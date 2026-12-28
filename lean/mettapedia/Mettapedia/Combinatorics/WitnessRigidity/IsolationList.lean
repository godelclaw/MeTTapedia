import Mettapedia.Combinatorics.WitnessRigidity.LabelList
import Mettapedia.Combinatorics.WitnessRigidity.IsolationAnchor

/-!
# Universal affine lists for a bounded collection of solution sets
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Isolation
open Finset CrossRead LabelCover
open scoped Classical

noncomputable section

variable {X Y : Type*} [Fintype Y]

abbrev Matrix (n : ℕ) := Fin n → Fin 2

def sectionSet {n : ℕ} (w : Seed Y (Matrix n)) : Finset (Bits Y) :=
  univ.filter (fun y => label w y = 0)

/-- Include empty fibers. No rank or consistency assumption is imposed. -/
def Affine (S : Finset (Bits Y)) := ∃ (n : ℕ) (w : Seed Y (Matrix n)), S = sectionSet w

theorem hits_iff {n : ℕ} (w : Seed Y (Matrix n)) (A : Finset (Bits Y)) :
    hits label A (0 : Matrix n) w = 1 ↔ ∃! y, y ∈ A ∧ y ∈ sectionSet w := by
  unfold hits
  rw [tick_sum,card_eq_one]
  constructor
  · rintro ⟨y,hy⟩
    have he (z : Bits Y) : z ∈ A ∧ z ∈ sectionSet w ↔ z = y := by
      have hh := Finset.ext_iff.mp hy z
      simpa [sectionSet] using hh
    exact ⟨y,(he y).mpr rfl,fun z => (he z).mp⟩
  · rintro ⟨y,hy,hz⟩
    refine ⟨y,?_⟩
    ext z
    simp [sectionSet] at hy hz ⊢
    exact ⟨fun h => hz z h.1 h.2,by rintro rfl; exact hy⟩

def AtScale (s n : ℕ) := 2*s ≤ 2^n ∧ 2^n ≤ 4*s

theorem some_scale (A : Finset (Bits Y)) (ha : A.Nonempty) :
    ∃ n : Fin (Fintype.card Y + 2), AtScale A.card n.val := by
  let k := Nat.clog 2 (2*A.card)
  have he : A.card ≤ 2^Fintype.card Y :=
    (card_le_univ A).trans (by simp [Bits])
  have hb : k ≤ Fintype.card Y + 1 := Nat.clog_le_of_le_pow (by rw [pow_succ]; omega)
  refine ⟨⟨k,by omega⟩,Nat.le_pow_clog (by decide) _,?_⟩
  have hp := card_pos.mpr ha
  have hk : 0 < k := Nat.clog_pos (by decide) (by omega)
  have hh : 2^k.pred < 2*A.card := Nat.pow_pred_clog_lt_self (by decide) (by omega)
  change 2^k ≤ 4*A.card
  rw [← Nat.succ_pred_eq_of_pos hk,pow_succ]
  omega

variable [Fintype X]

theorem fixed_scale {b : ℕ} (hx : Fintype.card X ≤ 2^b)
    (A : X → Finset (Bits Y)) (n : ℕ) :
    ∃ U : Fin (8*(b+1)) → Finset (Bits Y),
      (∀ j, Affine (U j)) ∧ ∀ x, AtScale (A x).card n →
        ∃ j, ∃! y, y ∈ A x ∧ y ∈ U j := by
  let S := univ.filter (fun x => AtScale (A x).card n)
  let R (x : X) (w : Seed Y (Matrix n)) := hits label (A x) 0 w = 1
  have hf : Frequent R S := by
    intro x h
    obtain ⟨h₁,h₂⟩ := (mem_filter.mp h).2
    have he : Fintype.card (Matrix n) - 1 + 1 = 2^n := by
      rw [Nat.sub_add_cancel Fintype.card_pos]
      simp [Matrix]
    apply one_bound (regular (I := Y) (L := Matrix n)) (A x) 0
    · rwa [he]
    · rwa [he]
  obtain ⟨w,hw⟩ := simultaneous ((card_le_univ S).trans hx) hf
  refine ⟨fun i => sectionSet (w i),fun j => ⟨n,w j,rfl⟩,?_⟩
  intro x h
  obtain ⟨j,hj⟩ := hw x (mem_filter.mpr ⟨mem_univ _,h⟩)
  exact ⟨j,(hits_iff (w j) (A x)).mp hj⟩

abbrev Menu (n b : ℕ) := Fin (n+2) × Fin (8*(b+1))

theorem universal {b : ℕ} (hx : Fintype.card X ≤ 2^b) (R : X → Bits Y → Prop) :
    ∃ F : Menu (Fintype.card Y) b → Finset (Bits Y), (∀ k, Affine (F k)) ∧ Valid R F := by
  let A (x : X) := univ.filter (R x)
  choose U hu hs using fixed_scale hx A
  refine ⟨fun k => U k.1.val k.2,fun k => hu _ _,?_⟩
  rintro x ⟨y,hy⟩
  obtain ⟨n,hn⟩ := some_scale (A x) ⟨y,mem_filter.mpr ⟨mem_univ _,hy⟩⟩
  obtain ⟨j,hj⟩ := hs n.val x hn
  exact ⟨(n,j),by simpa [Success,A] using hj⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.Isolation
