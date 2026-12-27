import MettapediaFourColor.LocalPortEndPiece

/-!
# List rigidity on a minimal end piece

Use a name on one end of an edge that its other end cannot use.
A new critical subset would separate the end piece.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.EndPiece
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Ring
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
local instance (V : Type) : DecidableEq V := Classical.typeDecidableEq V
variable {V : Type} {G : SimpleGraph V} {S T U C : Finset V}
  {L : V → Finset Ink} {x y z b : V} {c : Ink}

theorem contained (ok : Enough G S L) (bad : Critical G S L) (p : Last G S C b)
    (hx : x ∈ C) (hy : y ∈ C) (e : G.Adj x y) : L x ⊆ L y := by
  intro i hi
  by_contra no
  obtain ⟨T,sub,stuck⟩ := critical fun w => bad.bad (fixed (G := G) hi w)
  have miss := avoids ok (p.inside hx) e no sub stuck
  have off : x ∉ T := fun h => Finset.notMem_erase x S (sub h)
  have stay {a d : V} (ma : a ∈ T) (md : d ∈ S.erase x) (e : G.Adj a d) :=
    closed (deleting ok (p.inside hx) i) sub stuck ma md e
  by_cases hb : b ∈ T
  · refine no_separation p (fun v => v ≠ x ∧ v ∉ T) hx
      (fun h => h.1 rfl) (fun h => h.2 hb) ?_ hy ⟨e.ne.symm,miss⟩
    intro u v hu _ a uv
    by_cases eq : v = x
    · exact .inl eq
    exact .inr ⟨eq,fun m => a.2 (stay m (Finset.mem_erase.mpr ⟨a.1,p.inside hu⟩) uv.symm)⟩
  obtain ⟨z,hz,xz⟩ := touches bad (p.inside hx) sub stuck
  have inside := (p.boundary hx (Finset.mem_erase.mp (sub hz)).2 xz).resolve_right
    (fun h => hb (h ▸ hz))
  refine no_separation p (fun v => v ∈ T) hx off hb ?_ inside hz
  intro u v _ hv hu uv
  exact (eq_or_ne v x).imp_right fun d => stay hu (Finset.mem_erase.mpr ⟨d,hv⟩) uv

theorem same (ok : Enough G S L) (bad : Critical G S L) (p : Last G S C b)
    (hx : x ∈ C) (hy : y ∈ C) : L x = L y := by
  let T := C.filter fun v => L x = L v
  have m : x ∈ T := Finset.mem_filter.mpr ⟨hx,rfl⟩
  have a : Attached G S T b := by
    refine ⟨(Finset.filter_subset _ _).trans p.inside,p.anchor,
      fun h => p.outside (Finset.mem_filter.mp h).1,⟨_,m⟩,?_⟩
    intro u v hu hv uv
    obtain ⟨i,d⟩ := Finset.mem_filter.mp hu
    rcases p.boundary i hv uv with j|r
    · exact .inl (Finset.mem_filter.mpr ⟨j,d.trans (Finset.Subset.antisymm
        (contained ok bad p i j uv) (contained ok bad p j i uv.symm))⟩)
    exact .inr r
  exact (Finset.mem_filter.mp (p.least a (Finset.filter_subset _ _) hy)).2

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.EndPiece
