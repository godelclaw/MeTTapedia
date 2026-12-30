import Mettapedia.Combinatorics.WitnessRigidity.FiberCornerBoundary

/-!
# A genuine passing completion for the tested coordinates of a corner
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiberCorner
open Finset CrossRead SkipLaw SkipTrace PercentRead FiberMonitor FiberReserve
open scoped Classical

noncomputable section


variable {I B V : Type} [Fintype I] [AddCancelCommMonoid V]
variable {v : I → V} {s : V} {x y z p q : Bits I} {S T U : Finset I} {i j : I}
variable {d : B → Block I} {a c : B} {G : I → I → Prop}

theorem splice (hst : S ⊆ T) (hn : a ≠ c)
    (hx : Selected d v s S x) (hp : Selected d v s S p) (hq : Selected d v s S q)
    (wx : Pass d x) (wp : Pass d p) (wq : Pass d q)
    (hu : Varies (pad d T) a x p) (hv : Varies (pad d T) c x q)
    (ha : Agrees p y ((pad d T a).reads p)) (hc : Agrees q y ((pad d T c).reads q))
    (hr : ∀ k, k ≠ a → k ≠ c → Agrees x y ((pad d T k).reads x)) :
    ∃ z, cell v s z ∧ Pass d z ∧ ∀ i, single (pad d T) a c x i → z i = y i := by
  have ha' : Agrees p y ((d a).reads p) := fun _ h => ha _ (mem_union_left _ h)
  have hc' : Agrees q y ((d c).reads q) := fun _ h => hc _ (mem_union_left _ h)
  have hr' : ∀ k, k ≠ a → k ≠ c → Agrees x y ((d k).reads x) :=
    fun k hk hk' _ h => hr k hk hk' _ (mem_union_left _ h)
  obtain ⟨z,hz,he⟩ := balance (S := S) (y := fill d a c x p q y) hx.valid hp.valid hq.valid
    (fun _ hi => varies_on hu hn.symm _ (hst hi)) (fun _ hi => varies_on hv hn _ (hst hi))
    (fun _ hi hl => observed (hx.covered _ hi hl) (hp.covered _ hi hl) (hq.covered _ hi hl)
      (varies_of hu) (varies_of hv) ha' hc' hr' hn)
  refine ⟨z,hz,?_,fun i hi => (he i (fun h => single_out hi (hst h))).trans
    (ite_eq_left (Or.inl (single_of hi)))⟩
  intro k
  by_cases hk : k = a
  · subst k
    apply (d a).pass p _ _ (wp a)
    intro i hi
    rw [he i (hp.out hi)]
    exact (ite_eq_left (Or.inr (Or.inl hi))).trans (ha' i hi)
  by_cases hl : k = c
  · subst k
    apply (d c).pass q _ _ (wq c)
    intro i hi
    rw [he i (hq.out hi)]
    exact (ite_eq_left (Or.inr (Or.inr hi))).trans (hc' i hi)
  apply (d k).pass x _ _ (wx k)
  intro i hi
  rw [he i (hx.out hi)]
  unfold fill
  split
  · exact hr' k hk hl i hi
  rfl

theorem local_sound [Nonempty B] (hg : ∀ i j, G i j → G j i)
    (h : ∀ z, cell v s z → Pass d z → Legal G z) (S : Finset I) :
    Corners G (pad d (boundary G S)) (Selected d v s S) := by
  refine ⟨fun _ hx hp _ hy => one hg h hx hp hy,?_⟩
  intro a c hn x p q hx hp hq wx wp wq hu hv y ha hc hr
  obtain ⟨z,hz,hw,he⟩ := splice (inside _ _) hn hx hp hq wx wp wq hu hv ha hc hr
  intro i j hij hi hj
  exact h z hz hw hij.1 ((he _ hij.2.1).trans hi) ((he _ hij.2.2).trans hj)

end

end Mettapedia.Combinatorics.WitnessRigidity.FiberCorner
