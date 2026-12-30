import MettapediaFourColor.LocalPortTrackFree

/-!
# A bounded chain of forced colours characterizes every blocked hub
-/
namespace FourColor.Augment.Local.Port.Vertex.Widen.Track
open SimpleGraph Mettapedia.GraphTheory.FourColor
open Port.Dual Dual.Moment RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {g : Fin (n + 1) → Ink} {h : Ink}

def slot (g : Fin (n + 1) → Ink) (h : Ink) (i : Fin (n + 1)) (c : Ink) :=
  c ≠ h ∧ c ≠ g i ∧ c ≠ g (next i)

theorem nonempty (g : Fin (n + 1) → Ink) (h : Ink) (i : Fin (n + 1)) :
    ∃ c, slot g h i c :=
  (show ∀ x y z : Ink, ∃ d, d ≠ x ∧ d ≠ y ∧ d ≠ z by decide +kernel) h (g i) (g (next i))

theorem alternate (ok : ∀ i, g i ≠ g (next i))
    (no : ¬∃ i x, Only (slot g h i) x) :
    ∃ p : Fin (n + 1) → Bool, ∀ i, p i ≠ p (next i) := by
  refine ⟨fun i => decide (g i = h),fun i => ?_⟩
  have yes : g i = h ∨ g (next i) = h := by
    by_contra e
    push Not at e
    have unique : ∀ a b c : Ink, b ≠ a → c ≠ a → b ≠ c →
        ∃ x, Only (fun d => d ≠ a ∧ d ≠ b ∧ d ≠ c) x := by
      unfold Only
      decide +kernel
    exact no ⟨i,unique h _ _ e.1 e.2 (ok i)⟩
  rcases yes with a|a
  · have d : g (next i) ≠ h := a ▸ (ok i).symm
    simp [a,d]
  have d : g i ≠ h := a ▸ ok i
  simp [a,d]

theorem decide_cap (ok : ∀ i, g i ≠ g (next i)) :
    (∃ r, Cap g h r) ↔ ¬Clash (n + 1) next (slot g h) := by
  have e : (∃ r, Cap g h r) ↔ ∃ r, Solves next (slot g h) r := by
    simp only [Solves,slot,Cap,next,and_assoc]
  rw [e]
  refine ⟨fun ⟨r,s⟩ => clear s,fun good => ?_⟩
  by_cases a : ∃ i x, Only (slot g h i) x
  · obtain ⟨i,x,t⟩ := a
    exact pinned (nonempty _ _) good t
  apply free _ (nonempty _ _ _) (alternate ok a)
  intro i c
  by_contra fail
  have eq {x} (t : slot g h i x) : x = c :=
    (of_not_not fun d => fail ⟨x,t,d⟩).symm
  obtain ⟨x,f⟩ := nonempty g h i
  exact a ⟨i,c,eq f ▸ f,fun _ => eq⟩

variable {W : Type} {H : SimpleGraph W} (k : H.Coloring Ink)
  (z : Fin (n + 1) → W) (step : ∀ i : Fin (n + 1), next i ≠ i)

theorem attached :
    (∃ full : (WheelColouring.graph H next (touches z) step).Coloring Ink,
      (∀ i, full (.inl i) = k i) ∧ full (.inr none) = h) ↔
      ∃ r, Cap (k ∘ z) h r := by
  constructor
  · rintro ⟨full,old,pole⟩
    let w := WheelColouring.observe H _ _ step full
    refine ⟨w.rim,fun i => ?_⟩
    have t (v : W) (a : touches z i v) : w.rim i ≠ full (.inl v) :=
      w.boundary_ne i v a
    rw [← pole,Function.comp_apply,Function.comp_apply,← old,← old]
    exact ⟨w.center_ne i,t _ (.inl rfl),t _ (.inr rfl),w.rim_ne i⟩
  rintro ⟨r,t⟩
  let w : WheelColouring.Witness next (touches z) (k : W → Ink) :=
    ⟨h,r,fun i => (t i).1,fun i => (t i).2.2.2,by
      rintro i v (rfl|rfl)
      · exact (t i).2.1
      · exact (t i).2.2.1⟩
  exact ⟨WheelColouring.extend H _ _ step k w,fun _ => rfl,rfl⟩

theorem obstruction (rim : ∀ i, H.Adj (z i) (z (next i))) :
    (¬∃ full : (WheelColouring.graph H next (touches z) step).Coloring Ink,
      ∀ i, full (.inl i) = k i) ↔
      ∀ h, Clash (n + 1) next (slot (k ∘ z) h) := by
  have e (h : Ink) := (attached (h := h) k z step).trans (decide_cap fun i => k.valid (rim i))
  constructor
  · intro no h
    by_contra f
    obtain ⟨r,t,_⟩ := (e h).mpr f
    exact no ⟨r,t⟩
  rintro all ⟨r,t⟩
  exact (e _).mp ⟨r,t,rfl⟩ (all _)

end
end FourColor.Augment.Local.Port.Vertex.Widen.Track
