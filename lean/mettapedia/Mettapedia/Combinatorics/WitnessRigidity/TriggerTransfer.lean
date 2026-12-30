import Mettapedia.Combinatorics.WitnessRigidity.FiberLiftPool
import Mettapedia.Combinatorics.WitnessRigidity.TriggerPredicate

/-!
# One choice of local tests for every terminal of every branch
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
variable {dom : Bits J → Prop} {sat : Bits J → Word E r → Prop}
variable {F : A → K → Column E r}

def Encodes (T : I → Finset E) (dom : Bits J → Prop) (sat : Bits J → Word E r → Prop) :=
  ∀ a : Setting E r, ∃ p : Wiring I J, p.Separate univ ∧
    ∀ x, dom (p.bit x) ∧ sat (p.bit x) = Answers T a x

variable [Fintype A]

theorem priced (hg : FiberCorner.Resistant D G) (ht : Represents T (Legal G))
    (he : Encodes T dom sat)
    (ha : Fintype.card A * (RereadGap.ball I g).card ≤ 2^limit (Fintype.card I) D)
    (hh : g + h ≤ limit (Fintype.card I) D) (hv : ∀ j, Light (v j) h)
    (hm : Selector v s M out dom sat F (Fintype.card I / 95))
    (a : Setting E r) (hu : ∀ j z, (M j).query z = none →
      (missing (F j (out j z)) a).card ≤ g) :
    ∃ j, 2^(Fintype.card I / D) < Fintype.card (Q j) := by
  obtain ⟨p,hp,hw⟩ := he a
  let good (j) (x) (k) := Success (Answers T a x) (F j) k ∧ (missing (F j k) a).card ≤ g
  have hc (j) : Certifies G (good j) g :=
    local_certificates ht (a := a) (F := F j)
      (fun _ _ hz => hz.1) (fun _ _ _ hz => hz.2)
  have ho := hm.cover G hw (fun x => ⟨_,present T a x⟩)
    ((min_le_right _ _).trans (show (aliases p univ).card + Fintype.card I / 95 ≤
       Fintype.card I / 95 by rw [(aliases_empty _ _).mpr hp,card_empty,zero_add]))
  have hcov : FiberLift.Covers p G v s M out good (Fintype.card I / 95) :=
    ⟨ho.positive,fun j x h l z h' => ⟨ho.correct j x h _ _ h',hu _ _ h'.terminal⟩⟩
  exact FiberLift.transfer hg hc hcov (fun j => short_of_light (light p (hv j))) hh ha

theorem pooled (hg : FiberCorner.Resistant D G) (ht : Represents T (Legal G))
    (he : Encodes T dom sat)
    (ha : Fintype.card A * (RereadGap.ball I g).card ≤ 2^limit (Fintype.card I) D)
    (hh : g + h ≤ limit (Fintype.card I) D) (hv : ∀ j, Light (v j) h)
    (hm : Selector v s M out dom sat F (Fintype.card I / 95))
    {U : Finset (Column E r)} (hu : Pool M out F U) {w : ℕ}
    (hk : U.card * (w*2^r + 3^r)^Fintype.card E < (3^r)^Fintype.card E * (1+w)^g) :
    ∃ j, 2^(Fintype.card I / D) < Fintype.card (Q j) := by
  obtain ⟨a,h⟩ := room (fun u : U => u.val) (w := w) (g := g)
    (by rw [Fintype.card_coe];exact hk)
  exact priced hg ht he ha hh hv hm a fun j z hz => (h ⟨_,hu j z hz⟩).le

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger
