import Mettapedia.Combinatorics.WitnessRigidity.WitnessCutShared

/-!
# Budget inequalities for common, multiple and ambiguous witnesses
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WitnessCut
open Finset CrossRead ProbeProjection Isolation SkipLaw SkipEdge SkipTrace SkipSparse SkipLoad
open scoped Classical

noncomputable section

variable {I X J K Y T : Type*} {U : Finset I} {A P : Bits I → Prop}
variable {f : X → Bits I} {w : ℕ} {R : Bits I → Y → Prop} {F : K → Finset Y}

variable {G : I → I → Prop} {H : Finset (I × I)}
variable {d : Y} {k : K} {yes : K → Prop}

variable {C : Type*} {paint : I × I → C} {side : I → Bool} {s : ℕ} [Fintype I]

variable {D : Finset I → Prop} [Fintype C] [Nonempty I]

variable {S : Finset Y} {a b : ℕ}

omit [Fintype I] [Nonempty I] in
theorem anchor_determines (hd : Decodes (fun x => Success (R x) F) yes P)
    (ha : ∀ x, R x d) (hu : ∀ x, P x → Alone (R x) d)
    (hk : d ∈ F k) : Determines R ((F k).erase d) P := by
  have hh (x z : Bits I) (he : ∀ y ∈ (F k).erase d, R x y ↔ R z y) (hx : P x) :
      P z := by
    have hs := (alone_success (hu x hx) F k).mpr hk
    have hz : Success (R z) F k := by
      refine (success_congr (P := R x) (fun y hy => ?_)).mp hs
      by_cases hn : y = d
      · subst y;exact iff_of_true (ha _) (ha _)
      exact he y (mem_erase.mpr ⟨hn,hy⟩)
    exact (hd _ _ hz).mp ((hd _ _ hs).mpr hx)
  exact fun x z he => ⟨hh x z he,hh z x (fun y hy => (he y hy).symm)⟩

omit [Fintype I] [Nonempty I] in
theorem successful_cover (hd : Decodes (fun x => Success (R x) F) yes P)
    (hv : ∀ x, P x → ∃ k, Success (R x) F k) :
    ∀ x, P x → ∃ k, Sufficient R P (F k) x := by
  intro x hx
  obtain ⟨k,hk⟩ := hv x hx
  refine ⟨k,fun z he => ?_⟩
  exact (hd z k ((success_congr he).mp hk)).mp ((hd x k hk).mpr hx)

theorem Built.budget (h : Built (fun U => Shared U R (2^a) (2^w)) univ)
    (hg : Host G side paint s) (hs : 0 < s) (hd : Determines R S (Legal G)) :
    242424*s < Fintype.card C * (a + w*S.card) := by
  apply h.splits.requirement hg hs
  intro U hu
  rw [pow_add,pow_mul]
  exact hu.good.view hd

theorem Built.cover [Fintype K] (h : Built (fun U => Shared U R (2^a) (2^w)) univ)
    (hg : Host G side paint s) (hs : 0 < s)
    (hc : ∀ x, Legal G x → ∃ k, Sufficient R (Legal G) (F k) x)
    (hb : ∑ k, (2^w)^(F k).card ≤ 2^b) :
    242424*s < Fintype.card C * (a+b) := by
  apply h.splits.requirement hg hs
  intro U hu
  rw [pow_add]
  obtain ⟨msg,hm⟩ := hu.good.cover hc
  exact view_of_finite msg (by rw [Fintype.card_fin];exact Nat.mul_le_mul_left _ hb) hm

end

end Mettapedia.Combinatorics.WitnessRigidity.WitnessCut
