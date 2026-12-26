import MettapediaFourColor.LocalPortBendFour

/-!
# Counting the incidences used by the two missing centres

Keep the darts of the face that run inside the octagon. Every
boundary position has at least one such dart. Each of the two
positions at the common edge has at least two.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Bend
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24OrbitFaceCyclicOrder GoertzelV24BridgelessFaceTwoSided
open GoertzelV24TwoDefectParity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
  {u : Face D} {m n : G.Dart} {p q : Face D → Ink} {f h : Sym2 V → Ink}
  {d : Fin 6 → G.Dart} {i j : Fin 6} (g : Geometry G)

open Phase.Region.Splice Phase.Region.Splice.Barrier
variable {v : Fin 8 ↪ V} (b : Joined G (around D) v)
  {u' : Fin 6 ↪ V} {x y k : Face D} {a : Bool} {c c' : Face D → F2}

def hidden (D : Data G) (v : Fin 8 ↪ V) (x : Face D) :=
  (Dual.rim D x).filter (inPatch v)

theorem hidden_mem (e : G.Dart) (keep : inPatch v e) (out : outer D e = x) :
    e.symm ∈ hidden D v x :=
  Finset.mem_filter.mpr ⟨(on_rim _).mpr out,keep.symm⟩

theorem consumed (i : Fin 6) : 1 ≤ (hidden D v (row b i)).card := by
  apply Finset.card_pos.mpr
  rw [read_row]
  fin_cases i
  · exact ⟨_,hidden_mem (dart b.top.lm) ⟨Barrier.on_rim v _,Barrier.on_rim v _⟩ rfl⟩
  · exact ⟨_,hidden_mem (dart b.top.kl) ⟨Barrier.on_rim v _,Barrier.on_rim v _⟩ rfl⟩
  · exact ⟨_,hidden_mem (dart b.top.jk) ⟨Barrier.on_rim v _,Barrier.on_rim v _⟩ rfl⟩
  · exact ⟨_,hidden_mem (dart b.bottom.lm) ⟨Barrier.on_rim v _,Barrier.on_rim v _⟩ rfl⟩
  · exact ⟨_,hidden_mem (dart b.bottom.kl) ⟨Barrier.on_rim v _,Barrier.on_rim v _⟩ rfl⟩
  · exact ⟨_,hidden_mem (dart b.bottom.jk) ⟨Barrier.on_rim v _,Barrier.on_rim v _⟩ rfl⟩

include sphere g in
theorem double (root : k = row b 0 ∨ k = row b 3) : 2 ≤ (hidden D v k).card := by
  have pair (u w : G.Dart) (a : inPatch v u) (c : inPatch v w)
      (uk : outer D u = k) (wk : outer D w = k) (sep : u.fst ≠ w.fst) :
      2 ≤ (hidden D v k).card := by
    exact Finset.one_lt_card.mpr
      ⟨_,hidden_mem u a uk,_,hidden_mem w c wk,fun eq =>
        sep (congrArg (fun e : G.Dart => e.snd) eq)⟩
  rw [read_row] at root
  rcases root with rfl | rfl
  · exact pair (dart b.top.lm) (dart b.bottom.ij)
      ⟨Barrier.on_rim v _,Barrier.on_rim v _⟩ ⟨Barrier.on_rim v _,Barrier.on_rim v _⟩
      rfl (corner sphere g b.top.lm b.bottom.ij b.top.rm b.bottom.ri).symm
      (v.injective.ne (show (3 : Fin 8) ≠ 4 by decide))
  exact pair (dart b.bottom.lm) (dart b.top.ij)
    ⟨Barrier.on_rim v _,Barrier.on_rim v _⟩ ⟨Barrier.on_rim v _,Barrier.on_rim v _⟩
    rfl (corner sphere g b.bottom.lm b.top.ij b.bottom.rm b.top.ri).symm
    (v.injective.ne (show (7 : Fin 8) ≠ 0 by decide))

theorem budget_outside (v : Fin 8 ↪ V) (k : Face D) :
    (outsideGraph D v).degree k + (hidden D v k).card ≤
      ShortFaces.size D.toRotationSystem k := by
  let R := Dual.rim D k
  let E := R.filter (fun m => ¬ inPatch v m)
  have incl : (outsideGraph D v).neighborFinset k ⊆ E.image (outer D) := by
    intro x h
    rw [mem_neighborFinset] at h
    obtain ⟨_,e,t,a,d⟩ := h
    exact Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨(on_rim _).mpr a,t⟩,d⟩
  have le := (Finset.card_le_card incl).trans Finset.card_image_le
  rw [card_neighborFinset_eq_degree] at le
  have sum : E.card + (hidden D v k).card = R.card := by
    rw [add_comm]
    exact Finset.card_filter_add_card_filter_not (inPatch v)
  exact (Nat.add_le_add_right le _).trans sum.le


end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Bend
