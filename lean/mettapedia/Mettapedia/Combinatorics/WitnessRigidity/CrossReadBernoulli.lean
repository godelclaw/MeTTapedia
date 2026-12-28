import Mettapedia.Combinatorics.WitnessRigidity.CrossReadIndependent

/-!
# An overlap bill for disjoint star tests and nonuniform product laws
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CrossRead
open Finset CrossMass
open scoped Classical

variable {I A B : Type*}

noncomputable section

variable {x y z : Bits I} {L : Reader I A} {R : Reader I B} {a : A} {b : B}
    {E : A → B → Prop} {edge : I → I → Prop} {i j k : I}
variable {p : Bits I → A} {s : Bits I → B} {w : Bits I → ℝ}
variable [Fintype I] [Fintype A] [Fintype B] {C : ℝ}
variable {m : Bits I → ℝ} {S T : Finset I}
variable {J : Type*} [Fintype J] {u v c : Bits I → J → I} {q t : ℝ} {a₀ : I → ℝ}

theorem Slice.independent (h : Slice edge L R E p s w)
    (hm : Distribution m) (hw : ∀ y, w y ≤ m y)
    (hp : Determines L p w) (hs : Determines R s w) (hc : 0 < C)
    (hi : Independent m a₀)
    (hr : ∀ x, w x ≠ 0 →
      1 ≤ C * ∏ i ∈ L.reads (p x) ∩ R.reads (s x), matchProb a₀ x i) :
    Costed p s w C :=
  h.price hm hw hp hs hc fun x hx => hi.ratio hm (hr x hx)

theorem Slice.disjoint (h : Slice edge L R E p s w)
    (hm : Distribution m) (hw : ∀ y, w y ≤ m y)
    (hp : Determines L p w) (hs : Determines R s w)
    (hi : Independent m a₀) (hd : Separate L R E) : Costed p s w 1 := by
  apply h.independent hm hw hp hs one_pos hi
  intro x hx
  simp [disjoint_iff_inter_eq_empty.mp (hd (h.active x hx))]

theorem Slice.bernoulli {r : ℕ} (h : Slice edge L R E p s w)
    (hm : Distribution m) (hw : ∀ y, w y ≤ m y)
    (hp : Determines L p w) (hs : Determines R s w)
    (hi : Independent m a₀) (hc : 0 < C)
    (hc' : ∀ x, w x ≠ 0 →
      1 ≤ C * ∏ i ∈ L.reads (p x) ∩ R.reads (s x), matchProb a₀ x i)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hq : 0 < q) (hl : q ≤ 1)
    (hr : ∀ x, w x ≠ 0 → (Overlaps L R (p x) (s x)).card ≤ r)
    (hg : ∀ x, w x ≠ 0 → Function.Injective (c x) ∧
      ∀ j, SkippedStar edge L R (p x) (s x) (u x j) (v x j) (c x j))
    (hf : ∀ x, w x ≠ 0 → Pairs (u x) (v x) ∧
      ∀ j, a₀ (u x j) = t ∧ a₀ (v x j) = t) :
    (∑ x, w x)^3 * q ^ r ≤ C ^ 2 * (1 - (1 - q) * t * t) ^ Fintype.card J := by
  apply h.tail (h.independent hm hw hp hs hc hi hc') hg hr hm hw ht ht' hq hl
  intro x hx
  obtain ⟨hl,hh⟩ := hf x hx
  refine ⟨hl,fun j => ⟨?_,?_⟩⟩
  · rw [← (hh j).1]; exact hi _
  · rw [← (hh j).2]; exact hi _

end

end Mettapedia.Combinatorics.WitnessRigidity.CrossRead
