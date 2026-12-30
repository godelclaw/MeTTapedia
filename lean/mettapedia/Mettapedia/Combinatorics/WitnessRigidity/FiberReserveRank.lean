import Mettapedia.Combinatorics.WitnessRigidity.FiberReserveBranch

/-!
# A common reserve for a chain of finite observations
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiberReserve
open Finset CrossRead SkipProgram ResidualMemory FiberMonitor
open scoped Classical

noncomputable section


variable {I Q B : Type} {M : Machine I Q} {q : Q} {x y : Bits I}
variable {t u b : ℕ} {i j : I} {d : Bool} {f g : Test I} {U V : Finset I}

variable {F : Finset I → B} {r : Finset I → ℕ} {S T W : Finset I}

/-- Observations admit a one-site update, and each informative insertion
strictly increases a natural-valued rank. Other insertions may be ignored. -/
structure Ranked (F : Finset I → B) (r : Finset I → ℕ) : Prop where
  update : ∀ {U V i}, F U = F V → i ∉ U → i ∉ V → F (insert i U) = F (insert i V)
  grow : ∀ {U i}, i ∉ U → F (insert i U) ≠ F U → r U < r (insert i U)

theorem Ranked.enlarge (h : Ranked F r) (hs : S ⊆ W) (he : F S = F W) (hr : S.card ≤ r S)
    (hu : W ⊆ U) : ∃ T, T ⊆ U ∧ T ∩ W = S ∧ F T = F U ∧ T.card ≤ r T := by
  suffices hh : ∀ V : Finset I, Disjoint V W →
      ∃ T, T ⊆ V ∪ W ∧ T ∩ W = S ∧ F T = F (V ∪ W) ∧ T.card ≤ r T by
    simpa [sdiff_union_of_subset hu] using hh (U \ W) sdiff_disjoint
  intro V
  induction V using Finset.induction_on with
  | empty =>
    intro _
    rw [empty_union]
    exact ⟨S,hs,inter_eq_left.mpr hs,he,hr⟩
  | @insert i V hi ih =>
    rw [disjoint_insert_left,insert_union]
    rintro ⟨hw,hv⟩
    obtain ⟨T,ht,htw,het,hrt⟩ := ih hv
    have hn : i ∉ V ∪ W := by simp [hi,hw]
    have hn' : i ∉ T := fun h => hn (ht h)
    have hh := h.update het hn' hn
    by_cases h₁ : F (insert i T) = F T
    · exact ⟨T,ht.trans (subset_insert _ _),htw,h₁.symm.trans hh,hrt⟩
    refine ⟨insert i T,insert_subset_insert i ht,?_,hh,?_⟩
    · rw [← htw]
      ext j
      by_cases hj : j = i
      · simp [hj,hw]
      simp [hj]
    rw [card_insert_of_notMem hn']
    exact Nat.succ_le_of_lt (hrt.trans_lt (h.grow hn' h₁))
end

end Mettapedia.Combinatorics.WitnessRigidity.FiberReserve
