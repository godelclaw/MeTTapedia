import Mettapedia.Combinatorics.WitnessRigidity.GapSpare
import Mettapedia.Combinatorics.WitnessRigidity.GapDecay

/-!
# Every accepting history supplies a test even with a conflict allowance
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RereadGap
open Finset CrossRead CrossMass SkipLaw SkipTrace SkipEdge SkipMask SkipSparse SkipLoad
open scoped Classical

noncomputable section

variable {I B : Type*} [Fintype I] [Fintype B]
variable {G : I → I → Prop} {x y z : Bits I} {U F : Finset I}
variable {d : B → Block I} {a c : B} {w m : Bits I → ℝ} {P : Bits I → Prop}
variable {H K : Finset (I × I)} {side : I → Bool} {t : Bool}
variable {h r e ℓ k g D : ℕ}
variable {C : Type*} {pal : C → Finset (I × I)}
variable {paint : I × I → C} {b : ℕ} [Nonempty I]

theorem Margin.report (s : Margin (Fintype.card I) g D k ℓ)
    (hg : Allows G g d) (hi : ∀ j, Induced G (pal j))
    (hs : Across G side) (hl : ∀ i j, G i j → G j i) (u : Report I B C) :
    SkipMask.Small G (Event G side pal d (2*ℓ) u) ℓ := by
  obtain ⟨a,c,u⟩ := u
  by_cases hn : a = c
  · exact small_of_false _ _ (by simp [Event,hn])
  rcases u with ⟨j,r⟩|⟨t,h,r,e⟩
  · exact s.good hg (hi j) hl (fun i h => hs _ _ h rfl) hn (r := r)
      (fun _ hx => hx.2)
  · by_cases he : loss r e + 2*ℓ ≤ h.val
    · exact s.stars hg hs hl hn (t := t) (fun _ hx => hx.2.2) he
    · exact small_of_false _ _ (by simp [Event,he])

variable [Fintype C]

theorem Margin.surplus (s : Margin (Fintype.card I) g D k ℓ)
    (h : Host G side paint b) (hc : Allows G g d)
    (ht : Typical G x) (hb : Budget d x b)
    (hl : (2 + Fintype.card C) * Fintype.card B ^ 2 * (2*ℓ) ≤ Fintype.card I) :
    ∃ u, Event G side (palette G paint) d (2*ℓ) u x := by
  by_contra! hh
  have hn : Absent G side (palette G paint) d (2*ℓ) x := hh
  rw [add_mul,add_mul] at hl
  have hs := spare_access hn h.across h.toSparse h.half hc hb.pass hb.cap hb.repeatBound
    (by omega) s.skip
  have he := hn.direct h.toSparse hb.pass
  have hv := live_cost hc hb.pass h.toSparse hb.cap
  have hr := hb.repeatBound
  have hp : 0 < Fintype.card I := Fintype.card_pos
  have hw := s.skip
  unfold Typical at ht
  omega

theorem Margin.cover {Y : Type*} [Fintype Y] (s : Margin (Fintype.card I) g D k ℓ)
    (h : Host G side paint b) {blocks : Y → B → Block I}
    (hc : ∀ y, Allows G g (blocks y))
    (hb : ∀ x, Legal G x → ∃ y, Budget (blocks y) x b)
    (hl : (2 + Fintype.card C) * Fintype.card B ^ 2 * (2*ℓ) ≤ Fintype.card I) :
    growth^ℓ ≤ (200 * Fintype.card (Y × Report I B C) * factorCount I)^48 := by
  refine capacity (f := fun z : Y × Report I B C =>
      Event G side (palette G paint) (blocks z.1) (2*ℓ) z.2)
    h.sym (fun i he => h.across _ _ he rfl) h.degree h.dense (fun z => s.report (hc z.1) h.classes h.across h.sym z.2) ?_
  intro x hx ht
  obtain ⟨y,hy⟩ := hb x hx
  obtain ⟨u,hu⟩ := s.surplus h (hc y) ht hy hl
  exact ⟨(y,u),hu⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.RereadGap
