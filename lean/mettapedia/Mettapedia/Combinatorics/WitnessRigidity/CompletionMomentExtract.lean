import Mettapedia.Combinatorics.WitnessRigidity.CompletionMomentResidual

/-!
# A joint cover by active witnesses at a single changed record
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.CompletionMoment
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
  Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open scoped Classical
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {X Y W : Type*} [Fintype X] [Fintype Y] [Fintype W] {A : I → Type*}
variable {p : X → ℝ} {q : Y → ℝ} {f : X → ∀ i, A i} {g : Y → ∀ i, A i}
variable {t : (∀ i, A i) → W → Finset I} {w : (∀ i, A i) → W → ℝ}
variable {k r : ℕ}

def Cover {Z : Type*} (t : Z → W → Finset I) (w : Z → W → ℝ) (z : Z)
    (s : Finset W) := (∀ a ∈ s, w z a ≠ 0) ∧ s.biUnion (t z) = univ

def Exposes (p : X → ℝ) (q : Y → ℝ) (f : X → ∀ i, A i) (g : Y → ∀ i, A i)
    (t : (∀ i, A i) → W → Finset I) (w : (∀ i, A i) → W → ℝ) (k : ℕ) :=
  ∃ z, mass p f z ≠ mass q g z ∧ ∃ s : Finset W, s.card ≤ k ∧ Cover t w z s

omit [Fintype W] in
theorem Exposes.mono (h : Exposes p q f g t w k) (hle : k ≤ r) : Exposes p q f g t w r := by
  obtain ⟨z,hz,s,hs,hh⟩ := h
  exact ⟨z,hz,s,hs.trans hle,hh⟩

theorem extract {Z : Type*} (t : Z → W → Finset I) (w : Z → W → ℝ) {z : Z}
    (h : covers t w z (Fin k) ≠ 0) :
    ∃ s : Finset W, s.card ≤ k ∧ Cover t w z s := by
  obtain ⟨b,_,hb⟩ := exists_ne_zero_of_sum_ne_zero h
  have he : unionOf t z b = univ := by
    by_contra hn
    simp [hn] at hb
  have hv (j : Fin k) : w z (b j) ≠ 0 := by
    intro hn
    have hh := prod_eq_zero (s := univ) (f := fun i => w z (b i)) (mem_univ j) hn
    exact hb (by simp [hh])
  refine ⟨univ.image b,card_image_le.trans (by simp),?_,?_⟩
  · intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact hv i
  apply eq_univ_of_forall
  intro i
  have hi : i ∈ unionOf t z b := by rw [he]; exact mem_univ _
  obtain ⟨j,hj,h⟩ := mem_biUnion.mp hi
  exact mem_biUnion.mpr ⟨b j,mem_image_of_mem _ hj,h⟩

theorem exposed (hp : Law p) (hq : Law q) (h : Deletions p q f g) (ht : Local t w)
    (he : contrast p q f g (fun z => amount w z ^ k) ≠ 0) : Exposes p q f g t w k := by
  rw [moment hp hq h ht] at he
  obtain ⟨z,hz,hh⟩ := detectable he
  exact ⟨z,hz,extract t w hh⟩

omit [Fintype W] in
theorem cost (he : Exposes p q f g t w k)
    (hr : ∀ z a, w z a ≠ 0 → (t z a).card ≤ r) : Fintype.card I ≤ k*r := by
  obtain ⟨z,_,s,hs,hw,hh⟩ := he
  rw [← card_univ,← hh]
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _a ∈ s, r := sum_le_sum fun a ha => hr z a (hw a ha)
    _ = s.card * r := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hs

end Mettapedia.Combinatorics.WitnessRigidity.CompletionMoment
