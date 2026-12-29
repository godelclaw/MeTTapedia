import Mettapedia.Combinatorics.WitnessRigidity.AdviceEnsemble

/-!
# One satisfiable template for many separate filter lists
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AdviceChannel
open Finset CrossRead CrossMass SkipLaw SkipTrace SkipProgram PercentRead ProbeProjection Replication Isolation LabelCover
open scoped Classical

noncomputable section

variable {I : Type} {J K L Y : Type*} [Fintype I] [Fintype J] [Fintype Y]
variable {p : Wiring I J} {T : I → Finset L} {dom : Bits J → Prop}
variable {sat : Bits J → Bits Y → Prop} {F : K → Finset (Bits Y)}
variable {G : I → I → Prop} {μ : Bits I → ℝ} {D : ℕ}

def Promise {V : Type*} (dom : Bits J → Prop) (sat : Bits J → V → Prop) (z : Bits J) :=
  dom z ∧ ∃ y, sat z y

/-- Only satisfying, well-formed inputs impose an output condition. -/
def Allowed {V : Type*} (dom : Bits J → Prop) (sat : Bits J → V → Prop)
    (F : K → Finset V) (z : Bits J) (k : K) :=
  Promise dom sat z → Success (sat z) F k

structure Template (T : I → Finset L) (dom : Bits J → Prop) (sat : Bits J → Bits Y → Prop)
    (g : Bits Y → L) (d : Bits Y) (p : Wiring I J) : Prop where
  separate : p.Separate univ
  represents : ∀ x, dom (p.bit x) ∧ sat (p.bit x) = extend d g (Enabled T x)

variable {g : Bits Y → L} {d : Bits Y}

omit [Fintype I] [Fintype Y] in
theorem Template.promised (h : Template T dom sat g d p) (x : Bits I) :
    Promise dom sat (p.bit x) := by
  refine ⟨(h.represents x).1,d,?_⟩
  rw [(h.represents x).2]
  exact Or.inl rfl

omit [Fintype I] [Fintype Y] in
theorem Template.decodes (h : Template T dom sat g d p) (ht : Represents T (Legal G))
    (hf : Complete g F d) :
    Decodes (Allowed dom sat F ∘ p.bit) (fun k => d ∈ F k) (Legal G) := by
  intro x k hk
  have he := hk (h.promised x)
  rw [(h.represents x).2] at he
  exact (decode hf he).trans (ht x).symm

omit [Fintype Y] in
theorem Template.rare (h : Template T dom sat g d p) (ht : Represents T (Legal G))
    (hg : Resistant D G μ) (hf : Complete g F d) :
    AnswerBound μ p.bit (Allowed dom sat F) (2^(Fintype.card I / D))
      (Fintype.card I / 95) (Real.exp (-(Fintype.card I : ℝ) / D)) := by
  apply hg.transfer (h.decodes ht hf)
  rw [(aliases_empty _ _).mpr h.separate,card_empty,zero_add]
  exact min_le_right _ _

variable [AddCommGroup L] [Fintype L] [Fintype K]

theorem common {S : Type*} [Fintype S] (hg : Resistant D G μ) (ht : Represents T (Legal G))
    (he : Encodes T dom sat) (hq : 2 ≤ Fintype.card L) (F : S → K → Finset (Bits Y))
    (hk : Fintype.card S * Fintype.card K * Fintype.card L * (Fintype.card L - 1) <
      2^Fintype.card Y) :
    ∃ p : Wiring I J, p.Separate univ ∧ (∀ x, Promise dom sat (p.bit x)) ∧
      Simultaneous μ p.bit (fun a => Allowed dom sat (F a)) (2^(Fintype.card I / D))
        (Fintype.card I / 95) (Real.exp (-(Fintype.card I : ℝ) / D)) := by
  obtain ⟨w,d,hc⟩ := affine_complete (fun a : S × K => F a.1 a.2) hq
    (by rw [Fintype.card_prod]; exact hk)
  obtain ⟨p,hp,hw⟩ := he w d
  have h : Template T dom sat (label w) d p := ⟨hp,hw⟩
  exact ⟨p,hp,h.promised,fun a => h.rare ht hg (fun k => hc (a,k))⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.AdviceChannel
