import Mettapedia.Combinatorics.WitnessRigidity.CommitmentExpose

/-!
# Exactly which tests are indispensable when the common price must be the sum
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Commitment
open Finset JointTest TreeTransport UniformTransport ForestTransport RationalTransport
open scoped Classical
variable {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I]
variable {p : X → ℝ} {q : Y → ℝ} {f : I → X ⊕ Y → X ⊕ Y}
def Tests (I : Type*) [Fintype I] (T : (X → ℝ) → (Y → ℝ) → Prop) : Prop :=
  ∀ (d : I → X → Y → ℝ) p q, Law p → Law q →
    ∃ r s, Law r ∧ Law s ∧ T r s ∧ saving d p q ≤ saving d r s

def Meets (I : Type*) (T : (X → ℝ) → (Y → ℝ) → Prop) : Prop :=
  ∀ (f : I → X ⊕ Y → X ⊕ Y) p q, Law p → Law q → Separate f → AgreesOn f p q →
    ∃ r s, Law r ∧ Law s ∧ T r s ∧ AgreesOn f r s

def Essential (I : Type*) (p : X → ℝ) (q : Y → ℝ) := Pinned I p q ∧ ¬ Pure p q

variable {T : (X → ℝ) → (Y → ℝ) → Prop}

theorem tested (ht : Tests I T) : Meets I T := by
  intro f p q hp hq hf ha
  obtain ⟨r,s,hr,hs,hk,hl⟩ := ht (share f) p q hp hq
  rw [(one_iff hp hq hf).mpr ha] at hl
  exact ⟨r,s,hr,hs,hk,(one_iff hr hs hf).mp (le_antisymm (cap hr hs hf) hl)⟩

omit [Fintype I] in
theorem necessary (ht : Meets I T) (hp : Law p) (hq : Law q)
    (h : Essential I p q) : T p q := by
  obtain ⟨f,hf,ha,hu⟩ := exposed h.1 h.2
  obtain ⟨r,s,hr,hs,hk,hl⟩ := ht f p q hp hq hf ha
  obtain ⟨rfl,rfl⟩ := hu r s hr hs hl
  exact hk

def HasTest (T : (X → ℝ) → (Y → ℝ) → Prop) :=
  ∃ r s, Law r ∧ Law s ∧ T r s

variable [Nonempty I]

theorem sufficient (hh : HasTest T) (ht : ∀ p q, Law p → Law q → Essential I p q → T p q) :
    Tests I T := by
  intro d p q hp hq
  obtain ⟨r,s,hr,hs,_,_,hk,_,hl⟩ := improve hp hq (price d) d
  rw [saving_gain,saving_gain] at hl
  by_cases hn : Pure r s
  · obtain ⟨x,y,hx,hy,he⟩ := hh
    rw [hn.zero] at hl
    exact ⟨x,y,hx,hy,he,hl.trans (gap_nn hx hy d (fun _ _ => zero_le_one))⟩
  exact ⟨r,s,hr,hs,ht _ _ hr hs ⟨hk,hn⟩,hl⟩

theorem tests_iff [Nonempty X] [Nonempty Y] : Tests I T ↔
    HasTest T ∧ ∀ p q, Law p → Law q → Essential I p q → T p q := by
  refine ⟨fun ht => ⟨?_,fun _ _ hp hq => necessary (tested ht) hp hq⟩,fun h => sufficient h.1 h.2⟩
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y⟩ := ‹Nonempty Y›
  obtain ⟨r,s,hr,hs,hk,_⟩ := ht 0 _ _ (point_law x) (point_law y)
  exact ⟨r,s,hr,hs,hk⟩

theorem meets_iff (hh : HasTest T) : Meets I T ↔ Tests I T :=
  ⟨fun h => sufficient hh (fun _ _ hp hq => necessary h hp hq),tested⟩

end Mettapedia.Combinatorics.WitnessRigidity.Commitment
