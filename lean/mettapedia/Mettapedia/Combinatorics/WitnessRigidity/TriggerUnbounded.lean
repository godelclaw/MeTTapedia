import Mettapedia.Combinatorics.WitnessRigidity.TriggerTransfer

/-!
# No assumption on the number of available filters
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger
open Finset CrossRead Isolation FiberLift SkipLaw ProbeProjection FiberReserve FiberCorner SkipProgram Replication
open scoped Classical

noncomputable section

variable {I J A K : Type} [Fintype I] [Fintype J] {G : I → I → Prop}
variable {p : Wiring I J} {g h r D m L : ℕ}

variable {V Q : A → Type} [∀ j, AddCommGroup (V j)] [∀ j, Fintype (Q j)]
variable {v : ∀ j, J → V j} {s : ∀ j, V j} {M : ∀ j, Machine J (Q j)}
variable {ok : A → Bits I → K → Prop} {out : ∀ j, Q j → K}

variable {E : Type} [Fintype E] {T : I → Finset E}
variable {dom : Bits J → Prop} {sat : Bits J → Word E (copies L) → Prop}
variable {F : A → K → Column E (copies L)}

variable [Fintype A]

theorem state_count (ha : Fintype.card A ≤ 2^m) (hq : ∀ j, Fintype.card (Q j) ≤ 2^m) :
    Fintype.card (Σ j, Q j) ≤ 2^(2*m) := by
  rw [Fintype.card_sigma,two_mul,pow_add]
  have hh := sum_le_sum (s := univ) fun j _ => hq j
  rw [sum_const,card_univ,smul_eq_mul] at hh
  exact hh.trans (Nat.mul_le_mul_right _ ha)

/-- Each state has a fixed interpretation in its own branch. If all programs
were small, every column a state could name would fit the simultaneous bound. -/
theorem arbitrary (hg : FiberCorner.Resistant D G) (ht : Represents T (Legal G))
    (he : Encodes T dom sat)
    (hl : 0 < L) (hp : 0 < m) (hd : m ≤ Fintype.card I / D)
    (hn : Fintype.card E ≤ 2*L*m)
    (ha : Fintype.card A ≤ 2^m)
    (hb : 2^m * (RereadGap.ball I (4*m)).card ≤ 2^limit (Fintype.card I) D)
    (hh : 4*m + h ≤ limit (Fintype.card I) D)
    (hv : ∀ j, Light (v j) h)
    (hm : Selector v s M out dom sat F (Fintype.card I / 95)) :
    ∃ j, 2^m < Fintype.card (Q j) := by
  by_contra! hq
  let columns (a : Σ j, Q j) := F a.1 (out a.1 a.2)
  obtain ⟨a,hs⟩ := simultaneous hl hp hn (state_count ha hq) columns
  obtain ⟨j,hj⟩ := priced hg ht he ((Nat.mul_le_mul_right _ ha).trans hb) hh hv hm a
    (fun j z _ => (hs ⟨j,z⟩).le)
  exact hj.not_ge ((hq j).trans (Nat.pow_le_pow_right (by decide) hd))

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger
