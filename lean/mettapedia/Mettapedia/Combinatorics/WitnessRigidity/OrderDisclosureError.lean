import Mettapedia.Combinatorics.WitnessRigidity.OrderDisclosureTree

/-!
# Every visible threshold must be inspected with high probability
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.OrderDisclosure
open Finset DecisionObserver ObserverDensity
open scoped Classical

variable {I : Type*} [Fintype I]

noncomputable section

open JointTest

variable {X : Type*} [Fintype X] {q : X → ℝ} {D : X → Tree I}
  {R : (I → ℝ) → Prop} {α β : ℝ} {ε : I → ℝ} {s : Finset I}

def score (ε : I → ℝ) (T : Tree I) : ℝ := if Tree.run ε T then 1 else 0

def acceptance (q : X → ℝ) (D : X → Tree I) (ε : I → ℝ) :=
  mean q (fun x => score ε (D x))

def Accurate (q : X → ℝ) (D : X → Tree I) (R : (I → ℝ) → Prop) (α β : ℝ) :=
  ∀ ε, R ε → (∀ i, 0 ≤ ε i) →
    (Allowed ε → 1 - α ≤ acceptance q D ε) ∧ (¬ Allowed ε → acceptance q D ε ≤ β)

def hits (T : Tree I) := (Tree.path T).image active

def probed (s : Finset I) (T : Tree I) : ℝ := if s ∈ hits T then 1 else 0

theorem separate (D : X → Tree I) (hr : Stable R) (hs : Visible R s) :
    ∃ δ, R δ ∧ (∀ i, 0 ≤ δ i) ∧ ¬ Allowed δ ∧
      ∀ x, s ∉ hits (D x) → Tree.run δ (D x) = Tree.answer (D x) := by
  obtain ⟨hc,η,hr',hh,u,he⟩ := hs
  subst s
  let G := fun x => (Tree.path (D x)).filter (fun p => active p ≠ below η u)
  let F := univ.biUnion G
  have hf : ∀ p ∈ F, ∀ i, 0 ≤ p i := by
    intro p hp
    obtain ⟨x,_,hx⟩ := mem_biUnion.mp hp
    exact Tree.nonneg _ _ (mem_filter.mp hx).1
  have hn : ∀ p ∈ F, ¬ OnRay (below η u) p := by
    intro p hp h
    obtain ⟨x,_,hx⟩ := mem_biUnion.mp hp
    exact (mem_filter.mp hx).2 h.active_eq
  obtain ⟨a,b,ha,hb,hp,ht⟩ := split_separator hc hf hn
  refine ⟨_,hr _ hr' hh u a b ha hb,?_,ht,?_⟩
  · intro i
    unfold splitAt
    split
    · exact ha.le
    exact (ha.trans hb).le
  intro x hx
  refine (Tree.follows (fun p h => hp p ?_)).1
  exact mem_biUnion.mpr ⟨x,mem_univ _,mem_filter.mpr ⟨h,fun he =>
    hx (mem_image.mpr ⟨p,h,he⟩)⟩⟩

theorem coverage (hq : Law q) (ha : Accurate q D R α β) (hr : Stable R)
    (hs : Visible R s) (hε : R ε) (hp : ∀ i, 0 ≤ ε i) (hy : Allowed ε) :
    1 - α - β ≤ mean q (fun x => probed s (D x)) := by
  obtain ⟨δ,hd,hd',hn,hh⟩ := separate D hr hs
  have h : acceptance q D ε - acceptance q D δ ≤ mean q (fun x => probed s (D x)) := by
    simp only [acceptance,mean,← sum_sub_distrib,← mul_sub]
    apply sum_le_sum
    intro x _
    apply mul_le_mul_of_nonneg_left _ (hq.nn x)
    unfold probed
    split
    · unfold score
      split_ifs <;> norm_num
    next hx => simp [score,(Tree.yes hy (D x)).1,hh x hx]
  exact (sub_le_sub ((ha _ hε hp).1 hy) ((ha _ hd hd').2 hn)).trans h

end

end Mettapedia.Combinatorics.WitnessRigidity.OrderDisclosure
