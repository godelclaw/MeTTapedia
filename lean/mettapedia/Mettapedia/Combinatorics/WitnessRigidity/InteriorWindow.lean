import Mettapedia.Combinatorics.WitnessRigidity.InteriorTransport

/-!
# First failure of a three-parameter bound

A minimal failure has an equivalent sign code in which every positive
coordinate has weight strictly below seven quarters of its minimum.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace BoundaryRank

open Filtration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x T : Finset ι} {i j : ι} {b c : Bool}
  {m n r s t a : ℕ} {U V : Submodule F (Finset ι → F)}


def Window (f : Finset ι → F) (m : ℕ) :=
  Vanishes f m ∧ weight f < 2*2^m ∧ 1+m+4 ≤ finrank F (readings f)

def Narrow (f : Finset ι → F) (n : ℕ) :=
  ∀ i, 4*weight (cut F i true f) < 7*2^n

theorem Window.pos (a : Window f m) : 0 < weight f := by
  by_contra! h
  have z : readings f = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr ?_
    rintro u ⟨g,_,rfl⟩
    funext x
    have e : f x = 0 := by
      by_contra k
      exact h.not_gt (weight_pos.mpr ⟨x,k⟩)
    simp [e]
  have t := a.2.2
  rw [z,finrank_bot] at t
  omega

theorem Window.extra (a : Window f m) (p : Pivot f Y) (e : Y.card = m) : 4 ≤ rank f Y := by
  have t := a.2.2
  rw [dimension p,e] at t
  unfold rank
  omega

theorem Window.large (a : Window f m) : 4 ≤ m ∧ 2^m < weight f := by
  obtain ⟨Y,p,rfl⟩ := pivot_exact a.1 a.pos a.2.1
  have v := a.extra p rfl
  have pos := (tariff_mono v).trans (basic p)
  rw [charge_le,tariff,price_eq (by decide)] at pos
  norm_num at pos
  have h : 15*2^Y.card ≤ 8*weight f := by
    exact_mod_cast (show 15*(2:ℚ)^Y.card ≤ 8*weight f by linarith)
  have := a.2.1
  have := a.pos
  refine ⟨?_,by omega⟩
  have i : 3 ≤ Y.card := by
    by_contra! no
    interval_cases Y.card <;> norm_num at * <;> omega
  by_contra! no
  have e := two_samples (a.1.mono i)
  have := a.2.2
  have u := a.2.1
  rw [show Y.card = 3 by omega] at u
  norm_num at u
  omega

theorem Window.represent (a : Window (twist f) (n+1)) (ind : Indicator f)
    (ih : ∀ i b, ¬ Window (cut F i b (twist f)) n) :
    ∃ G : Finset (ι × Bool) → F, Window G (n+1) ∧ Narrow G n ∧
      SignCode.Checks (SignCode.library G) (SignCode.target G) := by
  have pieces (i : ι) : ∃ b u v, SmallPiece (twist f) n u ∧ SmallPiece (twist f) n v ∧
      side i b = u+v := by
    obtain ⟨b,low⟩ : ∃ b, weight (cut F i b (twist f)) < 2 * 2^n := by
      have := a.2.1
      rw [← split i false (twist f),pow_succ] at this
      by_contra! no
      have := no false
      have := no (!false)
      omega
    by_cases pos : 0 < weight (cut F i b (twist f))
    · obtain ⟨Y,hi,e,p⟩ := pivot_of_side a.1 pos low
      subst n
      have l := a.large
      have r : rank (cut F i b (twist f)) Y ≤ 3 := by
        by_contra! no
        have q := branch_pivot p hi b
        apply ih i b
        refine ⟨q.lower,low,?_⟩
        rw [dimension q]
        unfold rank at no
        omega
      exact round_or_small p hi (by omega) low (by rw [card_insert_of_notMem hi]; exact a.2.1)
        r (a.extra p (card_insert_of_notMem hi))
    exact ⟨b,single_piece (i := i) (b := b) (by omega)⟩
  obtain ⟨G,p,k,h,t⟩ := limited_recode ind (fun w => 4*w < 7*2^n)
    (fun _ _ _ _ => by omega) pieces
  refine ⟨G,⟨h.order.mp a.1,?_,by rw [← realization_rank h]; exact a.2.2⟩,t,h.checks (by decide)⟩
  rw [← h.weight_eq,← weight_twist]
  exact a.2.1

end BoundaryRank
end Mettapedia.Combinatorics.WitnessRigidity
