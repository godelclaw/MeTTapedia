import Mettapedia.Combinatorics.WitnessRigidity.TriggerRobust

/-!
# Separating the cost of the core from the capacity of an observation block
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger
open Finset CrossRead Isolation FiberLift SkipLaw ProbeProjection FiberReserve FiberCorner SkipProgram Replication FiberMonitor
open scoped Classical

noncomputable section

variable {I J A K Y : Type} [Fintype I] [Fintype J] {G : I → I → Prop}
variable {p : Wiring I J} {g h r D m L b : ℕ} {P : Finset Y → Prop}
variable {V Q : A → Type} [∀ j, AddCommGroup (V j)] [∀ j, Fintype (Q j)]
variable {v : ∀ j, J → V j} {s : ∀ j, V j} {M : ∀ j, Machine J (Q j)}
variable {out : ∀ j, Q j → K} {dom : Bits J → Prop} {sat : Bits J → Y → Prop}
variable {F : A → K → Finset Y}

variable {E : Type} [Fintype E] {T : I → Finset E}

variable [Fintype A]

/-- First freeze the meanings of all outputs. Choose one setting
against the heavy columns. Only then choose the common observation. -/
theorem robust (hg : FiberCorner.Resistant D G) (ht : Represents T (Legal G))
    {W : Word E (copies L) → Finset Y} (he : Expandable G T W dom sat)
    (hp : Antitone P) (hs : ∀ y, ResistantSet P (2^(2*m)) (W y))
    (hl : 0 < L) (hm : 0 < m) (hd : m ≤ Fintype.card I / D)
    (hn : Fintype.card E ≤ 2*L*m)
    (ha : Fintype.card A ≤ 2^m)
    (hb : 2^m * (RereadGap.ball I (4*m)).card ≤ 2^limit (Fintype.card I) D)
    (hh : 4*m + h ≤ limit (Fintype.card I) D)
    (hv : ∀ j, Light (v j) h)
    (hu : Bounded P v s M out dom sat F (Fintype.card I / 95)) :
    ∃ j, 2^m < Fintype.card (Q j) := by
  by_contra! hq
  let U (k : Σ j, Q j) := F k.1 (out k.1 k.2)
  have hc := state_count ha hq
  obtain ⟨a,hs'⟩ := simultaneous hl hm hn hc fun k => heavy P W (U k)
  obtain ⟨z,hz,hz'⟩ := (hs (center a)).escape _ hc U
  obtain ⟨p,hp',hw,hr⟩ := he a z hz
  have hf (j : A) (q : Q j) (h : z ∈ F j (out j q)) :
      center a ∈ heavy P W (F j (out j q)) :=
    mem_filter.mpr ⟨mem_univ _,hz' ⟨j,q⟩ h⟩
  have hcert (j : A) : Certifies G (permits P M out F (sat ∘ p.bit) j) (4*m) :=
    hr.certifies ht hp j (hf j) fun q => (hs' ⟨j,q⟩).le
  obtain ⟨j,hj⟩ := FiberLift.transfer hg hcert (hu.cover hp' hw hr)
    (fun j => short_of_light (light p (hv j))) hh ((Nat.mul_le_mul_right _ ha).trans hb)
  exact hj.not_ge ((hq j).trans (Nat.pow_le_pow_right (by decide) hd))

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger
