import Mettapedia.Combinatorics.WitnessRigidity.MarkedWidthAll
import Mettapedia.Combinatorics.WitnessRigidity.CycleIsolationRate

/-!
# Independent mixed list families on separated components
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.MarkedVolume
open Finset DynamicCover Profile ForestCut DistinctGraph MarkedLists MarkedTable MarkedWidth
open scoped Classical

variable {V : Type} {E : V → V → Prop} {A s t : Finset V} {v : V}

noncomputable def splice (s : Finset V) (x y : V → Colour × Bool) (i : V) :=
  if i ∈ s then x i else y i

theorem product (p : Minor E A s) (q : Minor E A t) (sym : Std.Symm E) (apart : Apart E s t) :
    ∃ r : Minor E A (s ∪ t), r.size = p.size * q.size := by
  let r : Minor E A (s ∪ t) := {
    I := p.I × q.I
    fi := inferInstance
    word := fun z => CycleVolume.mix s (p.word z.1) (q.word z.2)
    lists := fun z => splice s (p.lists z.1) (q.lists z.2)
    valid := by
      intro z v
      by_cases h : v ∈ s
      · simpa [splice,h] using p.valid z.1 v
      simpa [splice,h] using q.valid z.2 v
    proper := fun z => CycleVolume.legal_mix sym apart (p.proper z.1) (q.proper z.2)
    diag := by
      rintro ⟨i,a⟩ ⟨j,b⟩
      constructor
      · intro h
        refine Prod.ext ((p.diag i j).mp ?_) ((q.diag a b).mp ?_)
        · intro v hv
          simpa [splice,CycleVolume.mix,hv] using h v (mem_union_left _ hv)
        intro v hv
        have out := disjoint_right.mp apart.1 hv
        simpa [splice,CycleVolume.mix,out] using h v (mem_union_right _ hv)
      intro eq v hv
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      rcases mem_union.mp hv with left | right
      · simpa [splice,CycleVolume.mix,left] using (p.diag i i).mpr rfl v left
      have out := disjoint_right.mp apart.1 right
      simpa [splice,CycleVolume.mix,out] using (q.diag a a).mpr rfl v right }
  exact ⟨r,Fintype.card_prod _ _⟩

theorem convert_supply (h : CycleVolume.Supply CycleVolume.Exclusion 13 E s)
    (A : Finset V) : ∃ m : Minor E A s, 13^s.card ≤ m.size^4 := by
  obtain ⟨f,size,live⟩ := h
  let m : Minor E A s := {
    I := f.I
    fi := f.fi
    word := f.word
    lists := fun i => MarkedLists.pairs (f.test i)
    valid := fun _ => pairs_valid _ _
    proper := live
    diag := f.diag }
  exact ⟨m,size⟩

end Mettapedia.Combinatorics.WitnessRigidity.MarkedVolume
