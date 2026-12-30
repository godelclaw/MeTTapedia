import Mettapedia.Combinatorics.WitnessRigidity.PricedPatterns

/-!
# Ambiguity as a bound on the mass of one lower section per witness
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Priced.Layers
open Finset
open scoped Classical

noncomputable section

variable {W X P B : Type*} [Preorder P] [AddCommMonoid B] [LinearOrder B]
variable [IsOrderedCancelAddMonoid B] [ExistsAddOfLE B]
variable {R : W → X → Prop} {p : W → X → P} {S T U : Finset W}
variable {w v : W → B} {b c a : B}

def test (R : W → X → Prop) (p : W → X → P) (S : Finset W) (x : X) (a : P) :=
  S.filter (fun y => R y x ∧ p y x ≤ a)

theorem mem_test {y : W} {x : X} {d : P} :
    y ∈ test R p S x d ↔ y ∈ S ∧ R y x ∧ p y x ≤ d := mem_filter

def Light (R : W → X → Prop) (p : W → X → P) (S : Finset W) (w : W → B) (b : B) :=
  ∀ y ∈ S, ∃ x, R y x ∧ ∑ z ∈ test R p S x (p y x), w z ≤ b

def Positive (w : W → B) (S : Finset W) := ∀ y ∈ S, 0 < w y

def piece (T : Finset W) (a : B) (y : W) := if y ∈ T then a else 0

def Split (S T : Finset W) (a : B) (w v : W → B) :=
  (∀ y ∈ S, w y = piece T a y + v y) ∧ ∀ y ∈ S, 0 ≤ v y

omit [ExistsAddOfLE B] in
theorem drop (hs : Split S T a w v) (ha : 0 ≤ a) (hu : U ⊆ S)
    (ht : ∃ z ∈ U, z ∈ T) :
    a + ∑ y ∈ U, v y ≤ ∑ y ∈ U, w y := by
  obtain ⟨z,hz,hz'⟩ := ht
  have he : a ≤ ∑ y ∈ U, piece T a y := by
    have hh := single_le_sum (f := piece T a) (s := U) (fun y _ => by
      unfold piece; split <;> simp [ha]) hz
    simpa [piece,hz'] using hh
  rw [sum_congr rfl (fun y hy => hs.1 y (hu hy)),sum_add_distrib]
  exact add_le_add_left he _

omit [ExistsAddOfLE B] in
theorem reduce (hs : Split S T a w v) (ha : 0 ≤ a) (hu : U ⊆ S)
    (ht : Covers R p S T) (hd : T ⊆ S) (h : Light R p S w (a + c)) :
    Light R p U v c := by
  intro y hy
  obtain ⟨x,hx,he⟩ := h _ (hu hy)
  obtain ⟨z,hz,hr,hp⟩ := ht _ (hu hy) x hx
  have hz' : z ∈ test R p S x (p y x) := mem_test.mpr ⟨hd hz,hr,hp⟩
  have hb := (drop hs ha (filter_subset _ _) ⟨z,hz',hz⟩).trans he
  refine ⟨x,hx,le_trans ?_ (le_of_add_le_add_left hb)⟩
  exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hu)
    (fun z hz _ => hs.2 z (mem_test.mp hz).1)

end

end Mettapedia.Combinatorics.WitnessRigidity.Priced.Layers
