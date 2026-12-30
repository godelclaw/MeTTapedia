import Mettapedia.Combinatorics.WitnessRigidity.FiberLiftResult

/-!
# Overlapping promises with certificates allowed to depend on the terminal
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiberLift
open Finset CrossRead ProbeProjection FiberMonitor FiberReserve FiberCorner SkipLaw SkipTrace SkipProgram Replication
open scoped Classical

noncomputable section

variable {I J A K : Type} [Fintype I] [Fintype J] {G : I → I → Prop}
variable {p : Wiring I J} {g h r D : ℕ}

variable {V Q : A → Type} [∀ j, AddCommGroup (V j)] [∀ j, Fintype (Q j)]
variable {v : ∀ j, J → V j} {s : ∀ j, V j} {M : ∀ j, Machine J (Q j)}
variable {ok : A → Bits I → K → Prop} {out : ∀ j, Q j → K}

/-- Soundness is local to the branch. Only one trace per independent
input must reach a terminal with the required effective cost. -/
structure Covers (p : Wiring I J) (G : I → I → Prop)
    (v : ∀ j, J → V j) (s : ∀ j, V j) (M : ∀ j, Machine J (Q j))
    (out : ∀ j, Q j → K) (ok : A → Bits I → K → Prop) (r : ℕ) : Prop where
  positive : ∀ x, Legal G x → ∃ j, cell (v j) (s j) (p.bit x) ∧
    ∃ l z, Halt (M j) (p.bit x) (M j).start l z ∧ cost p l ≤ r
  correct : ∀ j x, cell (v j) (s j) (p.bit x) →
    ∀ l z, Halt (M j) (p.bit x) (M j).start l z → ok j x (out j z)

theorem Covers.expand (hc : Covers p G v s M out ok r)
    (he : ∀ j, Certifies G (ok j) g) :
    FiberCorner.Solves G (A := A × Root I g) (V := fun a => V a.1 × ℕ)
      (Q := fun a => Q a.1)
      (fun a => pin a.2.val (coeff p (v a.1)))
      (fun a => (s a.1 - offset p (v a.1),0))
      (fun a => decideWith p (M a.1) (out a.1) G (ok a.1) a.2.val) r := by
  constructor
  · intro x hx
    obtain ⟨j,hj,l,z,ht,hr⟩ := hc.positive x hx
    obtain ⟨S,hs,hz,hv⟩ := he j _ hx _ (hc.correct j x hj l z ht)
    exact ⟨(j,⟨S,RereadGap.mem_ball.mpr hs⟩),pin_iff.mpr ⟨pull_iff.mp hj,hz⟩,
      arrive ht hv hr⟩
  rintro ⟨j,T⟩ x hx hw
  obtain ⟨hj,hz⟩ := pin_iff.mp hx
  exact sound hz (hc.correct j x (pull_iff.mpr hj)) hw

variable [Fintype A]

theorem transfer (hg : FiberCorner.Resistant D G)
    (he : ∀ j, Certifies G (ok j) g)
    (hc : Covers p G v s M out ok (Fintype.card I / 95))
    (hv : ∀ j, Short (coeff p (v j)) h)
    (hh : g + h ≤ limit (Fintype.card I) D)
    (ha : Fintype.card A * (RereadGap.ball I g).card ≤ 2^limit (Fintype.card I) D) :
    ∃ j, 2^(Fintype.card I / D) < Fintype.card (Q j) := by
  have hh' (a : A × Root I g) :
      Short (pin a.2.val (coeff p (v a.1))) (limit (Fintype.card I) D) := by
    intro T
    obtain ⟨U,hu,hc,he⟩ := pin_short (hv a.1) a.2.val T
    have hu' := RereadGap.mem_ball.mp a.2.property
    exact ⟨U,hu,hc.trans ((Nat.add_le_add_right hu' h).trans hh),he⟩
  have ha' : Fintype.card (A × Root I g) ≤ 2^limit (Fintype.card I) D := by
    simpa only [Fintype.card_prod,Root,Fintype.card_coe]
  obtain ⟨a,hs⟩ := hg _ _ _ _ _ _ ha' hh' (hc.expand he)
  exact ⟨a.1,hs⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.FiberLift
