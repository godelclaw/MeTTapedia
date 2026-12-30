import Mettapedia.Combinatorics.WitnessRigidity.PortLineHosts
import Mettapedia.Combinatorics.WitnessRigidity.TripleSelector
import Mettapedia.Combinatorics.WitnessRigidity.PortLineGrid

/-!
# A state lower bound on three-literal grids under arbitrary fixed injective observations
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PortLine
open Finset CrossRead SkipLaw SkipTrace SkipEdge SkipLoad RereadGap TripleCNF BinaryLock FiniteCoupling SkipProgram ProbeProjection ResidualMemory
open scoped Classical

noncomputable section

open scoped BigOperators

variable {I K Q V H : Type} [Fintype I] [Fintype K] {G : I → I → Prop}
variable {s : Slots I I 100} {side : I → Bool} {l : ℕ}

abbrev Fields (I : Type) := Body I 100 ⊕ I
abbrev Positions (I H : Type) := Address (Fields I) H

theorem addr_card : Fintype.card Addr = 8 := by simp [Addr]

theorem fields (I : Type) [Fintype I] :
    Fintype.card (Fields I) = 1 + 4129*Fintype.card I := by
  simp only [Fields,Body,Static,Byte,Half,PairBits,Addr,Bits,Fintype.card_unit,Fintype.card_sum,
    Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  ring

theorem sites (I : Type) [Fintype I] :
    Fintype.card (Site I 100) = 1 + 1120*Fintype.card I := by
  rw [site_count];ring

omit [Fintype I] in
theorem view_grid (π : Bits (Site I 100) → V) (s : Slots I I 100) (d : I → Byte)
    (x : Bits I) : view π (grid s d x) = observed (feasible s) (π ∘ wire s) d x := by
  ext v
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨y,hy,rfl⟩ := (models_iff ..).mp hz
    exact ⟨y,hy,rfl⟩
  rintro ⟨y,hy,rfl⟩
  exact ⟨_,(models_iff ..).mpr ⟨y,hy,rfl⟩,rfl⟩

def Costly {J : Type} [Fintype J] [Fintype Q] (p : Wiring I J) (M : Machine J Q)
    (l : ℕ) :=
  2^(3*l+1) < Fintype.card (bank M) ∧ (Free M → 2^(3*l+1) < Fintype.card Q) ∧
  (Fintype.card Q ≤ 2^l → ∃ q, 2^(2*l) < (questions p M q).card ∧ l < (overlap p M q).card)

theorem costly {J : Type} [Fintype J] [Fintype Q] {p : Wiring I J} {M : Machine J Q}
    (h : Solves G p M) (hg : ResidualMemory.Hard G side l) (hp : p.Separate univ) :
    Costly p M l := by
  have hh := h.cost (b := 0) hg (by rw [(Replication.aliases_empty _ _).mpr hp];simp)
  rw [pow_zero,mul_one] at hh
  have hu : 0 < 2^(3*l+1) := by positivity
  have hb : 2^(3*l+1) < Fintype.card (bank M) := by omega
  exact ⟨hb,fun hf => hb.trans_le hf.count,fun hq => h.single hg hq hp⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.PortLine
