import Mettapedia.Combinatorics.WitnessRigidity.ArcSampleCover
import Mettapedia.Combinatorics.WitnessRigidity.SelectiveBankCompile

/-!
# Dense inputs invalidate every blank answer despite the muted sites
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SelectiveBank
open Finset CrossRead SkipLaw RereadGap FiniteCoupling Isolation CrossMass Concentration PromiseDepth Real SkipSparse SkipLoad SkipTrace
open scoped Classical

noncomputable section

variable {I W K Ω : Type*} [Fintype I] [Fintype Ω] {G : I → I → Prop}
variable {R : Bits I → W → Prop} {d : W} {F : K → Finset W} {x : Bits I}
variable {μ : Ω → ℝ} {a : Ω → K} {U : Ω → Finset I} {t : ℝ}

variable {s : ℕ} {B H : Finset I}

theorem excluded [Nonempty I] (hg : Sparse G s)
    (hd : 99 * Fintype.card I ≤ (arcs G).card)
    (hh : 8*H.card ≤ Fintype.card I)
    (hx : (PromiseDepth.misses x : ℝ) ≤ 1/3*Fintype.card I) : ¬ Allowed G (mute H x) := by
  let V := univ.filter (fun i => x i = false)
  have he : mute H x = ArcSample.rest (H ∪ V) := by
    funext i
    cases hi : x i <;> by_cases hj : i ∈ H <;> simp [mute,ArcSample.rest,hj,V,hi]
  rw [he]
  intro hc
  have hh' := ArcSample.Covers.lower (show ArcSample.Covers G (H ∪ V) from hc) hg
  have hv : 3*V.card ≤ Fintype.card I := by
    have hh : 3*(PromiseDepth.misses x:ℝ) ≤ Fintype.card I := by linarith
    exact_mod_cast (show 3*(V.card:ℝ) ≤ Fintype.card I from hh)
  have := card_union_le H V
  have := Fintype.card_pos (α := I)
  omega

variable {D : Finset K}

theorem compile_gap {ε : ℝ} [Nonempty I] (hg : Sparse G s)
    (hd : 99 * Fintype.card I ≤ (arcs G).card)
    (hp : Promise G R F d) (hs : Signed R) (hh : 8*H.card ≤ Fintype.card I)
    (hk : ∀ k ∈ D, d ∈ F k)
    (hl : ∀ x, (weight x:ℝ) ≤ ε*Fintype.card I →
      ∃ k ∈ D, Success (R (mute H x)) F k) :
    ∃ (T : W → Pins I) (C : ↥D → Finset W),
      Computes T C ε (1/3) := by
  let Q (x : Bits I) := R (mute H x)
  obtain ⟨T,ht⟩ := (hs.mute H).compile
  refine ⟨T,fun k => row Q F d k,?_,?_⟩
  · intro x hx ha
    obtain ⟨k,hi,hu⟩ := hl x hx
    exact (row_iff ht (hp.common _) (hk k hi)).mp (ha ⟨k,hi⟩) hu
  intro x hx k
  apply (row_iff ht (hp.common _) (hk k k.property)).mpr
  exact fun hu => excluded hg hd hh hx (hp.safe _ _ (hk k k.property) hu)

end

end Mettapedia.Combinatorics.WitnessRigidity.SelectiveBank
