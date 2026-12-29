import Mettapedia.Combinatorics.WitnessRigidity.AdviceForest
import Mettapedia.Combinatorics.WitnessRigidity.HybridCost

/-!
# A lower bound for covers with a separate variable partition on every record
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ConflictHybrid
open Finset CrossRead Real Concentration ReadProduct SkipLaw SkipTrace SkipSparse SkipLoad
open scoped Classical BigOperators

noncomputable section

variable {I X J : Type*} [Fintype I] {G : I → I → Prop} {side : I → Bool}
variable {i j : I} {S : Finset I} {F : Finset (I × I)} {s n r l : ℕ}

variable {E : Finset (Stream I)}

variable {C : Type*} {paint : I × I → C} {owner : I → J} [Fintype J]

variable {L : Type*} [Fintype L] {A : L → Bits I → Prop}

/-- For each certificate, every recombination of independent inputs carrying
that certificate must obey the outer promise. The partition may depend on
the certificate. Its size, ordering and computation cost are unrestricted. -/
def Recombines (G : I → I → Prop) (s : ℕ) (A : Bits I → Prop) (owner : I → J) :=
  (∀ j, (part owner univ j).card ≤ 10101*s) ∧
  ∀ x : J → Bits I, (∀ j, Legal G (x j)) → (∀ j, A (x j)) → Near G (assemble owner x)

theorem cover (hg : Host G side paint s)
    (ha : ∀ x, Legal G x → ∃ q, A q x)
    (hr : ∀ q, ∃ owner : I → J, Recombines G s (A q) owner)
    (hl : Fintype.card L ≤ 2^l) :
    Fintype.card I ≤ 2040000000 * l := by
  choose g hh using fun x => ha (sample G side x) (sample_legal hg.sym hg.across x)
  obtain ⟨E,he,hg',hc⟩ := cell g
  obtain ⟨u,hu⟩ := he
  obtain ⟨owner,ho,hr⟩ := hr (g u)
  refine record_cost hg ⟨u,hu⟩ (hc.trans (Nat.mul_le_mul_right _ hl)) ho ?_
  intro v
  apply hr
  · exact fun _ => sample_legal hg.sym hg.across _
  exact fun j => by rw [hg' _ hu _ (v j).property];exact hh _

theorem cover_exponential (hg : Host G side paint s)
    (ha : ∀ x, Legal G x → ∃ q, A q x)
    (hr : ∀ q, ∃ owner : I → J, Recombines G s (A q) owner)
    (hl : 2040000000 * l < Fintype.card I) : 2^l < Fintype.card L :=
  lt_of_not_ge (fun he => hl.not_ge (cover hg ha hr he))

theorem all_large :
    ∃ B D : ℕ, 0 < B ∧ 0 < D ∧ ∃ m₀ : ℕ, 0 < m₀ ∧ ∀ m ≥ m₀,
      ∃ (G : SkipHosts.Vertex (Fin m) → SkipHosts.Vertex (Fin m) → Prop)
        (s : ℕ), (∀ i j, G i j → G j i) ∧ Across G SkipHosts.color ∧
        (∀ i, (nb G i).card ≤ 100) ∧ m+m < B*s ∧
        AdviceChannel.Resistant D G (AdviceChannel.target G) ∧
        ∀ (L J : Type) [Fintype L] [Fintype J] (A : L → Bits (SkipHosts.Vertex (Fin m)) → Prop),
          (∀ x, Legal G x → ∃ q, A q x) →
          (∀ q, ∃ owner : SkipHosts.Vertex (Fin m) → J, Recombines G s (A q) owner) →
          2^((m+m)/2040000001) < Fintype.card L := by
  obtain ⟨B,D,hb,hd,m₀,hm₀,h⟩ := AdviceChannel.geometric
  refine ⟨B,D,hb,hd,m₀,hm₀,?_⟩
  intro m hm
  obtain ⟨G,paint,s,hg,_,hu,hr⟩ := h m hm
  refine ⟨G,s,hg.sym,hg.across,hg.degree,hu,hr,?_⟩
  intro L J _ _ A ha hc
  apply cover_exponential hg ha hc
  rw [show Fintype.card (SkipHosts.Vertex (Fin m)) = m+m by simp [SkipHosts.Vertex]]
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.ConflictHybrid
