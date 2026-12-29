import Mettapedia.Combinatorics.WitnessRigidity.AdviceDeterministic
import Mettapedia.Combinatorics.WitnessRigidity.AdviceNormal

/-!
# Hard distributions from directed witnesses at the exact edge threshold
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AdviceChannel
open Finset CrossRead CrossMass SkipLaw SkipTrace SkipProgram PercentRead ProbeProjection ProbeProjection.Rows Isolation LabelCover PrefixFormula PrefixFormula.Scale
open scoped Classical

noncomputable section

variable {I : Type} {Y R K L : Type*} [Fintype I] [Fintype Y] [Fintype R]
variable {s : Finset (Bits I)} {T : I → Finset L} {b k t : ℕ}

variable {G : I → I → Prop} {μ : Bits I → ℝ} {D : ℕ}
variable {e : Tag Y ↪ Bits R} {F : K → Finset (Bits Y)}

def RareIssue {J : Type*} [Fintype J] (P : Bits J → Prop) (S : Bits J → Bits Y → Prop)
    (F : K → Finset (Bits Y)) (v D : ℕ) :=
  ∃ ν, UniqueLaw ν P S ∧ AnswerBound ν id (Allowed P S F) (2^(v/D)) (v/95) (tail v D)

omit [Fintype Y] in
theorem RareIssue.of_projection {J : Type*} [Fintype J] {P : Bits J → Prop}
    {S : Bits J → Bits Y → Prop} {p : Wiring I J} {yes : K → Prop}
    (hg : Resistant D G μ) (hs : p.Separate univ)
    (hu : ∀ x, Legal G x → P (p.bit x) ∧ ∃! y, S (p.bit x) y)
    (he : Decodes (Allowed P S F ∘ p.bit) yes (Legal G)) :
    RareIssue P S F (Fintype.card I) D := by
  have hc : min (p.support univ).card ((Replication.aliases p univ).card + Fintype.card I / 95)
      ≤ Fintype.card I / 95 := by
    rw [(Replication.aliases_empty _ _).mpr hs,card_empty,zero_add]
    exact min_le_right _ _
  refine ⟨observe μ p.bit,⟨observed hg.toDistribution _,?_⟩,(hg.transfer he hc).observe⟩
  intro z hz
  obtain ⟨x,hx,rfl⟩ := observed_support hg.toDistribution hz
  exact hu x (hg.legal hx)

omit [Fintype Y] in
theorem DirectedFormula.rare (h : DirectedFormula (forbidden G) e b F)
    (hg : Resistant D G μ) : RareIssue (dom e b) (sat e b) F (Fintype.card I) D := by
  obtain ⟨d,p,hs,hp,hr,yes,hy⟩ := h
  have he : Decodes (Allowed (dom e b) (sat e b) F ∘ p.bit) yes (Legal G) :=
    fun x k hk => (hy x k (hk (hp x))).trans (forbidden_iff G x)
  apply RareIssue.of_projection hg hs _ he
  intro x hx
  have hu := hr.alone ((forbidden_iff G x).mpr hx)
  exact ⟨(hp x).1,d,hr.common x,fun _ hy => (hu _).mp hy⟩

omit [Fintype Y] in
theorem RareIssue.lower {J : Type*} [Fintype J] {P : Bits J → Prop} {S : Bits J → Bits Y → Prop}
    {v : ℕ} (h : RareIssue P S F v D) (hv : 0 < v) (hd : 0 < D)
    {Q : Type} [Fintype Q] {M : Machine J Q} {out : Q → K}
    (hs : Replication.Solves M out P S F (v/95)) :
    2^(v/D) < Fintype.card Q := by
  obtain ⟨_,hν,hb⟩ := h
  by_contra! hq
  have he := hb Q M _ hq (guaranteed hs)
  rw [always_issues hs hν] at he
  apply (not_lt_of_ge he)
  apply Real.exp_lt_one_iff.mpr
  rw [neg_div]
  exact neg_neg_of_pos (by positivity)

end

end Mettapedia.Combinatorics.WitnessRigidity.AdviceChannel
