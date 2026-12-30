import Mettapedia.Combinatorics.WitnessRigidity.FiberLiftSelector

/-!
# A common pool of columns under arbitrary branch-dependent interpretations
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiberLift
open Finset CrossRead ProbeProjection FiberMonitor FiberReserve FiberCorner SkipLaw SkipTrace SkipProgram Replication Isolation LabelCover
open scoped Classical

noncomputable section

variable {I J A K : Type} [Fintype I] [Fintype J] {G : I → I → Prop}
variable {p : Wiring I J} {g h r D : ℕ}

variable {V Q : A → Type} [∀ j, AddCommGroup (V j)] [∀ j, Fintype (Q j)]
variable {v : ∀ j, J → V j} {s : ∀ j, V j} {M : ∀ j, Machine J (Q j)}
variable {ok : A → Bits I → K → Prop} {out : ∀ j, Q j → K}

variable {Y L : Type} [Fintype L] [Fintype Y] [AddCommGroup L]
variable {T : I → Finset L} {dom : Bits J → Prop} {sat : Bits J → Bits Y → Prop}
variable {F : A → K → Finset (Bits Y)}

/-- Only columns assigned to actual terminals need to be counted. -/
def Pool (M : ∀ j, Machine J (Q j)) (out : ∀ j, Q j → K)
    (F : A → K → Finset (Bits Y)) (U : Finset (Finset (Bits Y))) :=
  ∀ j z, (M j).query z = none → F j (out j z) ∈ U

variable [Fintype A]

theorem pool_lower (hg : FiberCorner.Resistant D G) (ht : Represents T (Legal G))
    (he : Encodes T dom sat) (hq : 2 ≤ Fintype.card L)
    {U : Finset (Finset (Bits Y))} (hu : Pool M out F U)
    (hn : U.card * Fintype.card L * (Fintype.card L - 1) < 2^Fintype.card Y)
    (ha : Fintype.card A ≤ 2^limit (Fintype.card I) D)
    (hv : ∀ j, Light (v j) (limit (Fintype.card I) D))
    (hm : Selector v s M out dom sat F (Fintype.card I / 95)) :
    ∃ j, 2^(Fintype.card I / D) < Fintype.card (Q j) := by
  obtain ⟨w,d,hc⟩ := affine_complete (fun u : U => u.val) hq
    (by rw [Fintype.card_coe];exact hn)
  obtain ⟨p,hp,hw⟩ := he w d
  let R (x) := extend d (label w) (Enabled T x)
  let good (j) (x) (k) := Success (R x) (F j) k ∧ F j k ∈ U
  have hc' (j : A) : Certifies G (good j) 0 := by
    intro x hx k hk
    have hh : d ∈ F j k := (alone_success (extend_alone d (label w) ((ht x).mp hx))
      (F j) k).mp hk.1
    refine ⟨∅,by simp,fun _ hi => (notMem_empty _ hi).elim,?_⟩
    intro y _ hy
    apply (ht y).mpr
    exact (decode (k := (⟨F j k,hk.2⟩ : U)) hc hy.1).mp hh
  have hm' := hm.cover G hw (fun x => ⟨d,Or.inl rfl⟩)
    ((min_le_right _ _).trans (show (aliases p univ).card + Fintype.card I / 95 ≤
       Fintype.card I / 95 by rw [(aliases_empty _ _).mpr hp,card_empty,zero_add]))
  have hcov : Covers p G v s M out good (Fintype.card I / 95) :=
    ⟨hm'.positive,fun j x h l z h' => ⟨hm'.correct j x h _ _ h',hu _ _ h'.terminal⟩⟩
  apply transfer hg hc' hcov (fun j => short_of_light (light p (hv j))) (by simp)
  have he' : RereadGap.ball I 0 = {∅} := by ext; simp
  simpa only [he',card_singleton,mul_one] using ha

end

end Mettapedia.Combinatorics.WitnessRigidity.FiberLift
