import MettapediaFourColor.LocalPortFixedEdge

/-!
# Pulling back an exchange that keeps both anchors
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {k : ℕ} [NeZero k]

namespace Fixed

def places (i j : Fin (k + 1)) (a b : Ink) :=
  (List.finRange k).filter (fun x =>
    decide (x ≠ 0) && shore i j a b (decide (Dual.between i j x.castSucc)))

def Safe (i j : Fin (k + 1)) (a b : Ink) :=
  ¬ Dual.between i j (Fin.last k) ∨ (a ≠ 0 ∧ b ≠ 0) ∨ (a ≠ ink 1 ∧ b ≠ ink 1)

theorem seen_pass {w : Word (k + 1)} (hw : Anchored w)
    (i j : Fin (k + 1)) {a b : Ink} (ab : code a < code b) (safe : Safe i j a b) (m : ℕ) :
    Seen (pass (places i j a b) a b m) w ↔ Seen m (onArc i j a b w) := by
  unfold Seen
  rw [read_pass _ (first hw) ab]
  · apply iff_of_eq
    apply congrArg (Read m)
    funext r
    by_cases h : r = 0
    · subst r
      simp only [show (0 : Fin k) ∉ places i j a b by simp [places],ite_false,
        first hw,first (keep hw i j a b safe)]
    simp [places,front,onArc,op,h]
  · exact (List.nodup_finRange k).filter _
  simp [places]

omit [NeZero k] in
theorem safe_pairs {w : Word (k + 1)} (hw : Anchored w) (s : Axis) (h : s ∈ axes)
    {i j : Fin (k + 1)} (hi : Turn w s.1 i) (hj : Turn w s.1 j) :
    Safe i j 0 s.1 ∧ Safe i j s.2.1 s.2.2 := by
  constructor
  · by_cases eq : s.1 = ink 1
    · left
      have impossible : ¬Turn w s.1 (Fin.last k) := by
        rw [Turn,eq,Fin.last_add_one,hw.1,hw.2]
        decide +kernel
      rintro (⟨_,b⟩|⟨_,b⟩)
      · exact impossible (le_antisymm b (Fin.le_last _) ▸ hj)
      exact impossible (le_antisymm b (Fin.le_last _) ▸ hi)
    exact .inr (.inr ⟨by decide,eq⟩)
  refine .inr (.inl ?_)
  simp only [axes,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl <;> decide +kernel

omit [NeZero k] in
theorem fits_by_side (w : Word (k + 1)) (i j : Fin (k + 1)) {a : Ink}
    (f : Bool → Ink → Ink) (h : ∀ b, Legal a (f b)) :
    Dual.Fits w (fun x => f (decide (Dual.between i j x)) (w x)) a i j i j := by
  refine ⟨fun x => (h _).1 _,?_⟩
  intro x y moved fixed eq same _
  dsimp only at moved fixed
  have q : decide (Dual.between i j x) = decide (Dual.between i j y) := by simp only [same]
  rw [q] at moved
  exact (h _).2 _ _ eq moved fixed

end Fixed

end
end FourColor.Augment.Local.Port.Wheel.Parallel
