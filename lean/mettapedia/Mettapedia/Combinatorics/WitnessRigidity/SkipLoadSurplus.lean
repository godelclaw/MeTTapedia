import Mettapedia.Combinatorics.WitnessRigidity.SkipLoadPartition

/-!
# An unconditional surplus for locally sparse hosts with a small reread allowance
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SkipLoad
open Finset CrossMass CrossRead SkipLaw SkipTrace SkipEdge SkipMask SkipSparse
open scoped Classical

variable {I B : Type*}

noncomputable section

variable {G : I → I → Prop} {A K T V W : Finset I} {p : I × I} {i j : I} {k : ℕ}
variable [Fintype I]
variable {D : B → Finset I} {a c : B}
variable [Fintype B]
variable {x : Bits I} {d : B → Block I} {side : I → Bool} {t : Bool}
variable {C : Type*} {pal : C → Finset (I × I)} {ℓ : ℕ}
variable [Fintype C] {paint : I × I → C}
variable [Nonempty I]

structure Host (G : I → I → Prop) (side : I → Bool) (paint : I × I → C) (k : ℕ) : Prop
    extends Sparse G k where
  across : Across G side
  half : Half G
  dense : 9998 * Fintype.card I ≤ 100 * (arcs G).card
  classes : ∀ c, Induced G (palette G paint c)

structure Budget (d : B → Block I) (x : Bits I) (k : ℕ) : Prop where
  pass : Pass d x
  cap : ∀ a, ((d a).reads x).card ≤ k
  repeatBound : 10000 * (repeated d x).card ≤ Fintype.card I

theorem Host.surplus (h : Host G side paint k) (hc : Correct G d)
    (ht : Typical G x) (hb : Budget d x k)
    (hl : (2 + Fintype.card C) * Fintype.card B ^ 2 * ℓ ≤ Fintype.card I) :
    ∃ u, Event G side (palette G paint) d ℓ u x := by
  by_contra! hh
  have hn : Absent G side (palette G paint) d ℓ x := hh
  rw [add_mul,add_mul] at hl
  have hs := hn.skipped h.across h.toSparse h.half hc hb.pass hb.cap hb.repeatBound
    (by omega)
  have he := hn.direct h.toSparse hb.pass
  have hv := live_bound hc hb.pass h.toSparse hb.cap
  have hr := hb.repeatBound
  have hp : 0 < Fintype.card I := Fintype.card_pos
  unfold Typical at ht
  omega

theorem Host.bound {Y : Type*} [Fintype Y] (h : Host G side paint k)
    {blocks : Y → B → Block I} (hc : ∀ y, Correct G (blocks y))
    (hb : ∀ x, Legal G x → ∃ y, Budget (blocks y) x k)
    (hl : (2 + Fintype.card C) * Fintype.card B ^ 2 * ℓ ≤ Fintype.card I) :
    growth^ℓ ≤ (200 * Fintype.card (Y × Report I B C) * factorCount I)^48 := by
  refine control_bound hc h.classes h.across h.sym h.degree h.dense ?_
  intro x hx ht
  obtain ⟨y,hy⟩ := hb x hx
  exact ⟨y,h.surplus (hc y) ht hy hl⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.SkipLoad
