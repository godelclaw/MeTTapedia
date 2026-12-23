import Mettapedia.Combinatorics.WitnessRigidity.CompletionMomentCover

/-!
# Observation laws for adaptive witnesses with signed values

Only nonzero contributions need a reproducible trace. The other
population can have a different set of worlds and a different law.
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

def Local (t : (∀ i, A i) → W → Finset I) (w : (∀ i, A i) → W → ℝ) :=
  ∀ z y a, w z a ≠ 0 → (∀ i ∈ t z a, z i = y i) → t z a = t y a ∧ w z a = w y a

omit [Fintype I] [Fintype W] in
theorem Local.move (h : Local t w) {s : Finset I} {z y : ∀ i, A i} (a : W)
    (he : ∀ i ∈ s, z i = y i) (ha : available t w z s a ≠ 0) :
    available t w z s a = available t w y s a := by
  by_cases hs : t z a ⊆ s
  · have hh : w z a ≠ 0 := by simpa [available,hs] using ha
    obtain ⟨ht,hw⟩ := h z y a hh (fun i hi => he i (hs hi))
    simp [available,ht,hw]
  simp [available,hs] at ha

omit [Fintype I] in
theorem Local.agree (h : Local t w) {s : Finset I} {z y : ∀ i, A i}
    (he : ∀ i ∈ s, z i = y i) : seen t w z s = seen t w y s := by
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : available t w z s a = 0
  · by_cases hb : available t w y s a = 0
    · exact ha.trans hb.symm
    exact (h.move a (fun i hi => (he i hi).symm) hb).symm
  exact h.move a he ha

theorem proper (hp : Law p) (hq : Law q) (h : Deletions p q f g) (ht : Local t w)
    {s : Finset I} (hs : s ≠ univ) (P : ℝ → ℝ) :
    mean p (fun x => P (seen t w (f x) s)) = mean q (fun y => P (seen t w (g y) s)) := by
  obtain ⟨i,hi⟩ : ∃ i, i ∉ s := by by_contra! h; exact hs (eq_univ_of_forall h)
  obtain ⟨π,hπ,hm⟩ := (equal_iff hp.nn hq.nn).mp (h i)
  rw [← hπ.left,← hπ.right]
  refine sum_congr rfl ?_
  rintro ⟨x,y⟩ _
  rcases (hπ.nn (x,y)).eq_or_lt with he|he
  · simp [← he]
  have hw : seen t w (f x) s = seen t w (g y) s :=
    ht.agree (fun j hj => congrFun (hm x y he) ⟨j,fun hh => hi (hh ▸ hj)⟩)
  simp [hw]

end Mettapedia.Combinatorics.WitnessRigidity.CompletionMoment
