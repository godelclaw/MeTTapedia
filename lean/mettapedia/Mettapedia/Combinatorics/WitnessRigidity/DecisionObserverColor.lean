import Mettapedia.Combinatorics.WitnessRigidity.DecisionObserverExact

/-!
# Hyperedges of conflicting histories and purification of lossless memory
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.DecisionObserver
open Finset JointTest
open scoped Classical

variable {I X Y Z A : Type*} [Fintype X] [Fintype Y] [Fintype Z]
  [Fintype A] [Nonempty A]

noncomputable section

variable {B : I → X → A → ℝ} {C : I → Y → A → ℝ} {D : I → Z → A → ℝ}
  {t p ε δ : I → ℝ} {s : Finset I}

variable {K L : X → Y → ℝ}

def Edge (B : I → X → A → ℝ) (x : A → X) :=
  ∃ (s : Finset I) (p : I → ℝ) (b : A → A),
    s.card ≤ Fintype.card A ∧ (∀ i, 0 ≤ p i) ∧
    ∀ a, reward B s p (x a) a < reward B s p (x a) (b a)

def Colors (B : I → X → A → ℝ) (c : X → Y) :=
  ∀ x, Edge B x → ∀ y, ∃ a, c (x a) ≠ y

theorem support_test (h : Channel K) :
    Transfers B (coarse B K) 0 ↔
      ∀ x, Edge B x → ∀ y, ∃ a, K (x a) y = 0 := by
  constructor
  · intro ht x he y
    by_contra! hn
    obtain ⟨s,w,b,hs,hw,hb⟩ := he
    exact (failure_iff h).mpr
      ⟨s,w,y,x,b,hs,hw,fun a => ⟨(h.nn _ _).lt_of_ne (hn a).symm,hb a⟩⟩ ht
  intro hc
  by_contra hn
  obtain ⟨s,w,y,x,b,hs,hw,hb⟩ := (failure_iff h).mp hn
  obtain ⟨a,ha⟩ := hc x ⟨s,w,b,hs,hw,fun a => (hb a).2⟩ y
  exact (hb a).1.ne' ha

theorem thin (h : Channel K) (g : Channel L)
    (ht : Transfers B (coarse B K) 0) (hs : ∀ x y, K x y = 0 → L x y = 0) :
    Transfers B (coarse B L) 0 := by
  apply (support_test g).mpr
  intro x he y
  obtain ⟨a,ha⟩ := (support_test h).mp ht x he y
  exact ⟨a,hs _ _ ha⟩

def observe (c : X → Y) (x : X) (y : Y) : ℝ := if c x = y then 1 else 0

omit [Fintype X] in
theorem observed (c : X → Y) : Channel (observe c) := by
  constructor
  · intro x y
    unfold observe
    split <;> simp
  intro x
  simp [observe]

theorem coloring (c : X → Y) : Transfers B (coarse B (observe c)) 0 ↔ Colors B c := by
  rw [support_test (observed c),Colors]
  simp [observe]

theorem purify (h : Channel K) (ht : Transfers B (coarse B K) 0) :
    ∃ c : X → Y, (∀ x, 0 < K x (c x)) ∧ Colors B c := by
  have he (x : X) : ∃ y, 0 < K x y := by
    by_contra! hn
    have hh := sum_nonpos (s := univ) (fun y _ => hn y)
    rw [h.total] at hh
    exact one_pos.not_ge hh
  choose c hc using he
  refine ⟨c,hc,(coloring _).mp (thin h (observed c) ht ?_)⟩
  intro x y hy
  exact ite_eq_right (by rintro rfl; exact (hc x).ne' hy)

theorem memory (Y : Type*) [Fintype Y] :
    (∃ K : X → Y → ℝ, Channel K ∧ Transfers B (coarse B K) 0) ↔
      ∃ c : X → Y, Colors B c := by
  constructor
  · rintro ⟨K,h,ht⟩
    obtain ⟨c,_,hc⟩ := purify h ht
    exact ⟨_,hc⟩
  rintro ⟨c,hc⟩
  exact ⟨_,observed c,(coloring c).mpr hc⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.DecisionObserver
