import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderForced

/-!
# Collision graphs of three coefficients have at most one branching vertex
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

namespace Pairing

variable {I H P K U V W X Y : Type*} {n a b : ℕ}

namespace Plane

variable {F : Type*} [Field F] {i j u : F}

abbrev Pt (F : Type*) := F × F × F

variable {p q : Pt F}

def value (i j : F) (p : Pt F) := p.1 + (i+j)*p.2.1 + i*j*p.2.2

theorem commute (i j : F) (p : Pt F) : value j i p = value i j p := by
  unfold value
  ring

def Center (i : F) (p q : Pt F) :=
  p.1 + i*p.2.1 = q.1 + i*q.2.1 ∧ p.2.1 + i*p.2.2 = q.2.1 + i*q.2.2

theorem branching (hne : j ≠ u) (hj : value i j p = value i j q)
    (hu : value i u p = value i u q) : Center i p q := by
  unfold value at hj hu
  have he : p.2.1 + i*p.2.2 = q.2.1 + i*q.2.2 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
    linear_combination hj - hu
  exact ⟨by linear_combination hj - j * he,he⟩

theorem unique (hp : p ≠ q) (hi : Center i p q) (hj : Center j p q) : i = j := by
  by_contra hn
  have hc : p.2.2 = q.2.2 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
    linear_combination hi.2 - hj.2
  have hb : p.2.1 = q.2.1 := by linear_combination hi.2 - i * hc
  have ha : p.1 = q.1 := by linear_combination hi.1 - i * hb
  exact hp (Prod.ext ha (Prod.ext hb hc))

variable (e : F ↪ ℕ)

def side (i : F) (p q : Pt F) :=
  Center i p q ∨ ∃ j, value i j p = value i j q ∧ ¬ Center j p q ∧ e j < e i

theorem swap (i : F) (p q : Pt F) : side e i p q → side e i q p := by
  simp [side,Center,eq_comm]

theorem at_edge (he : value i j p = value i j q) :
    side e i p q ↔ Center i p q ∨ ¬ Center j p q ∧ e j < e i := by
  refine ⟨?_,?_⟩
  · rintro (h|⟨u,hu,hn,hl⟩)
    · exact .inl h
    rcases eq_or_ne u j with rfl|hne
    · exact .inr ⟨hn,hl⟩
    exact .inl (branching hne hu he)
  rintro (h|⟨hn,hl⟩)
  · exact .inl h
  exact .inr ⟨j,he,hn,hl⟩

theorem opposite (hi : i ≠ j) (hp : p ≠ q) (he : value i j p = value i j q) :
    side e i p q ↔ ¬side e j p q := by
  have hr : value j i p = value j i q := by rw [commute,commute i j q,he]
  rw [at_edge e he,at_edge e hr]
  have hu : ¬ (Center i p q ∧ Center j p q) := fun h => hi (unique hp h.1 h.2)
  rcases lt_or_gt_of_ne (e.injective.ne hi) with h|h <;>
    simp only [h,h.not_gt] <;> tauto

end Plane

end Pairing
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
