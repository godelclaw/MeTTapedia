import Mettapedia.Combinatorics.WitnessRigidity.SkipHostsDensity
import Mettapedia.Combinatorics.WitnessRigidity.SkipHostsPaint

/-!
# Simultaneous density and local sparsity for all sufficiently large halves
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SkipHosts
open Finset CrossMass CrossRead SkipLaw SkipTrace SkipEdge SkipMask SkipSparse SkipLoad SkipProgram
open scoped Classical

variable {V A : Type*}

noncomputable section


theorem exists_host (V : Type*) [Fintype V] {k : ℕ} (hm : 4000000 ≤ Fintype.card V)
    (hk : dilation * (10101*k) ≤ Fintype.card V) :
    ∃ (σ : Wiring V) (f : Vertex V × Vertex V → Dye), Host (adj σ) color f k := by
  have hh : (thin V ∪ crowded V k).card < (univ : Finset (Wiring V)).card := by
    have hu := thin_count V hm
    have hv := sparse_count V (by omega) hk
    have hl := card_union_le (thin V) (crowded V k)
    have hp : 0 < Fintype.card (Wiring V) := Fintype.card_pos
    rw [card_univ]
    omega
  obtain ⟨σ,_,hn⟩ := exists_mem_notMem_of_card_lt_card hh
  have hs := sparse (show σ ∉ crowded V k from fun h => hn (mem_union_right _ h))
  obtain ⟨f,hf⟩ := paint hs _ (Subset.refl _)
  have he := dense (show σ ∉ thin V from fun h => hn (mem_union_left _ h))
  exact ⟨σ,f,hs,sides σ,half σ,he,matching (sides σ) hf⟩

theorem parameters {d m : ℕ} (hd : 0 < d) (hu : dilation * 10101 ≤ d) (hm : d ≤ m) :
    dilation * (10101*(m/d)) ≤ m ∧ 2 * (m+m) ≤ (8*d) * (m/d) := by
  have hh := Nat.lt_div_mul_add (a := m) hd
  have hl := Nat.mul_le_mul_left d ((Nat.le_div_iff_mul_le hd).2
    (by simpa using hm : 1*d ≤ m))
  rw [Nat.mul_comm (m/d)] at hh
  rw [← Nat.mul_assoc,Nat.mul_assoc 8]
  exact ⟨(Nat.mul_le_mul_right _ hu).trans (Nat.mul_div_le _ _),by omega⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.SkipHosts
