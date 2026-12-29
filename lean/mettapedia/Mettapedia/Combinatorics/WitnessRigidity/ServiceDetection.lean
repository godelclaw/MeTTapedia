import Mettapedia.Combinatorics.WitnessRigidity.ServiceVisible

/-!
# A concrete test by integral repair budgets
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Service
open Finset FiniteCoupling
open scoped Classical BigOperators

noncomputable section


variable {X Z Y : Type*} [Fintype X] [Fintype Z] [Preorder Y]
variable {d : X → Y} {s : Z → Y} {p q : ℕ} {u v : Finset X}
variable {r : X → ℚ} {w : Z → ℚ}
variable {Y' : Type*} [Preorder Y'] {d' : X → Y'} {s' : Z → Y'}
variable {r' : X → ℚ} {w' : Z → ℚ}

def CanRepair (d : X → Y) (s : Z → Y) (k b : ℕ) :=
  ∃ E : Finset (X × Z), E.card ≤ b ∧ Routes ask (addPairs d s E) (fun _ => k)

def Detects (d : X → Y) (s : Z → Y) (d' : X → Y') (s' : Z → Y') (n : ℕ) :=
  ∃ k b : ℕ, 0 < k ∧ CanRepair (repeatMap n d') (repeatMap n s') k b ∧
    ¬CanRepair (repeatMap n d) (repeatMap n s) k b

theorem Profile.detects (h : Profile d s r w) (h' : Profile d' s' r' w') (n : ℕ) :
    Detects d s d' s' n ↔ Visible X Z w w' n := by
  unfold Detects CanRepair
  simp_rw [(h'.power n).repair,(h.power n).repair]
  constructor
  · rintro ⟨k,b,hk,⟨hc,he⟩,hne⟩
    exact ⟨k,hk,hc,he.trans_lt (lt_of_not_ge (fun hh => hne ⟨hc,hh⟩))⟩
  rintro ⟨k,hk,hc,hl⟩
  obtain ⟨b,hb⟩ := (h'.power n).integral_value k
  exact ⟨k,b,hk,⟨hc,hb.le⟩,fun hh => hl.not_ge (hh.2.trans_eq hb.symm)⟩

theorem Profile.detected (h : Profile d s r w) (he : Extends d s d' s')
    (h' : Profile d' s' r' w') :
    (∃ n, Detects d s d' s' n) ↔
      (∃ z, 1 < w z) ∧ ∃ x z, d' x ≤ s' z ∧ w z < r x := by
  simp_rw [h.detects h']
  exact h.visible_iff he h'

theorem Profile.eventually_detected (h : Profile d s r w) (he : Extends d s d' s')
    (h' : Profile d' s' r' w') (ht : ∃ n, Detects d s d' s' n) :
    ∃ n₀, ∀ n ≥ n₀, Detects d s d' s' n := by
  obtain ⟨hu,x,z,hxz,hx⟩ := (h.detected he h').mp ht
  simp_rw [h.detects h']
  exact h.amplify he h' hu hxz hx

end

end Mettapedia.Combinatorics.WitnessRigidity.Service
