import Mettapedia.Combinatorics.WitnessRigidity.IsolationBlocks
import Mettapedia.Combinatorics.WitnessRigidity.IsolationNormal

/-!
# Endpoint vectors are exactly the minimal violations of independence
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Isolation
open Finset CrossRead LabelCover SkipTrace SkipLaw
open scoped Classical

noncomputable section

variable {I : Type*} [Fintype I] {G : I → I → Prop} {side : I → Bool}

def forbidden (G : I → I → Prop) : Finset (Bits I) := (arcs G).image endpoints

theorem forbidden_iff (G : I → I → Prop) (x : Bits I) :
    ¬ generates (forbidden G) x ↔ Legal G x := by
  constructor
  · intro hn i j he hi hj
    apply hn
    refine ⟨endpoints (i,j),mem_image.mpr ⟨(i,j),by simp [he],rfl⟩,bit_order.mpr ?_⟩
    intro k hk
    rcases (endpoints_true _ _).mp hk with rfl|rfl <;> assumption
  rintro h ⟨a,ha,hle⟩
  obtain ⟨e,he,rfl⟩ := mem_image.mp ha
  have hh : G e.1 e.2 := (mem_filter.mp he).2
  exact h hh (bit_order.mp hle _ ((endpoints_true e e.1).mpr (Or.inl rfl)))
    (bit_order.mp hle _ ((endpoints_true e e.2).mpr (Or.inr rfl)))

theorem forbidden_proper (G : I → I → Prop) : Proper (forbidden G) :=
  (forbidden_iff G _).mpr (by simp [Legal])

theorem forbidden_basis (hc : Across G side) : basis (forbidden G) = forbidden G := by
  apply Subset.antisymm (basis_subset _)
  intro x hx
  refine mem_basis.mpr ⟨hx,fun y hy h => ?_⟩
  obtain ⟨e,he,rfl⟩ := mem_image.mp hx
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hy
  have hn := hc f.1 f.2 (mem_filter.mp hf).2
  have hi := (endpoints_true e f.1).mp
    (bit_order.mp h _ ((endpoints_true f f.1).mpr (Or.inl rfl)))
  have hj := (endpoints_true e f.2).mp
    (bit_order.mp h _ ((endpoints_true f f.2).mpr (Or.inr rfl)))
  funext k
  rw [Bool.eq_iff_iff,endpoints_true,endpoints_true]
  grind

end

end Mettapedia.Combinatorics.WitnessRigidity.Isolation
