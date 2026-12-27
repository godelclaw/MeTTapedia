import Mettapedia.Combinatorics.WitnessRigidity.SignedMarginalHistory

/-!
# Counting the freely specifiable observations
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SignedMarginal
open Finset LocalDistribution
open scoped Classical

variable {V A M : Type*} [Fintype V] [DecidableEq V] [Fintype A] [AddCommGroup M]
variable {s t : Finset V} {a b d : V → A} {w : (V → A) → M}

noncomputable section

variable {F : Visible V} {p q : Data V A M}
variable {H : Visible V} {u v : (V → A) → M} {e : V → A}

abbrev Index (F : Visible V) (d : V → A) := {a : V → A // F (support d a)}
abbrev Letters (d : V → A) (s : Finset V) := ∀ i : s, {c : A // c ≠ d i}

def fill (d : V → A) (s : Finset V) (b : Letters d s) : V → A :=
  fun i => if h : i ∈ s then (b ⟨i,h⟩).val else d i

omit [Fintype A] in
theorem support_fill (d : V → A) (s : Finset V) (b : Letters d s) :
    support d (fill d s b) = s := by
  ext i
  rw [mem_support]
  by_cases h : i ∈ s
  · simp [fill,h,(b ⟨i,h⟩).property]
  · simp [fill,h]

def listing (F : Visible V) (d : V → A) :
    (Σ s : {s : Finset V // F s}, Letters d s.val) ≃ Index F d := by
  let f : (Σ s : {s : Finset V // F s}, Letters d s.val) → Index F d :=
    fun ⟨s,b⟩ => ⟨fill d s.val b,by rw [support_fill]; exact s.property⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨s,b⟩ ⟨t,c⟩ h
    have e : fill d s.val b = fill d t.val c := congrArg Subtype.val h
    have he : s = t := by
      apply Subtype.ext
      simpa only [support_fill] using congrArg (support d) e
    subst t
    have : b = c := by
      funext i
      apply Subtype.ext
      simpa [fill,i.property] using congrFun e i.val
    rw [this]
  · rintro ⟨a,ha⟩
    refine ⟨⟨⟨support d a,ha⟩,fun i => ⟨a i,mem_support.mp i.property⟩⟩,?_⟩
    apply Subtype.ext
    funext i
    change (if _ : i ∈ support d a then a i else d i) = a i
    split
    · rfl
    · next hn => exact (not_ne_iff.mp (mt mem_support.mpr hn)).symm

def width (F : Visible V) (q : ℕ) := ∑ s : {s : Finset V // F s}, (q-1)^s.val.card

omit [Fintype V] in
theorem letters_count (d : V → A) (s : Finset V) :
    Fintype.card (Letters d s) = (Fintype.card A - 1)^s.card := by
  have nc (a : A) : Fintype.card {b : A // b ≠ a} = Fintype.card A - 1 := by
    rw [Fintype.card_subtype_compl (fun b => b = a)]
    simp
  unfold Letters
  rw [Fintype.card_pi]
  simp [nc]

theorem index_count (F : Visible V) (d : V → A) :
    Fintype.card (Index F d) = width F (Fintype.card A) := by
  rw [← Fintype.card_congr (listing F d),Fintype.card_sigma]
  exact sum_congr rfl fun s _ => letters_count d s.val

end

end Mettapedia.Combinatorics.WitnessRigidity.SignedMarginal
