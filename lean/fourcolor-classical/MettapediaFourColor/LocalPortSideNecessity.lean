import MettapediaFourColor.LocalPortSideOptions

/-!
# Every extension yields nonconflicting corners

Any triangle uses at least one of the first two colours. Chosen
pentagons in different triangles cannot touch. Otherwise a third
face between them is large, forcing three different colours
within a pair.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit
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

open Layer.Bend LowFaces
open Phase.Region.Splice Phase.Region.Splice.Barrier
variable {v : Fin 8 ↪ V} (b : Joined G (around D) v)
  {x y z : Face D}

variable {r : V → F2} {W : Finset V}

open Corners
variable {a : Face D → F2} {c : Face D → Ink}

theorem pair_bits (i j k : Ink) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (a : i.2 = j.2) (b : i.2 = k.2) : False := by
  have two : ∀ i j k : F2, i ≠ j → i ≠ k → j ≠ k → False := by decide +kernel
  exact two i.1 j.1 k.1 (fun e => ij (Prod.ext e a)) (fun e => ik (Prod.ext e b))
    (fun e => jk (Prod.ext e (a.symm.trans b)))

theorem proper (h : whole D c) : Vertex.Proper (dualGraph D) c := by
  rintro _ _ ⟨_,l,_,rfl,rfl⟩
  exact h l

theorem hits (h : whole D c) (s : Tile (lows D)) : ∃ x ∈ s.val, (c x).2 = 1 := by
  obtain ⟨i,j,k,b,d,e,eq⟩ := SimpleGraph.is3Clique_iff.mp s.property
  by_contra! no
  have zero (x : Face D) (hx : x ∈ s.val) : (c x).2 = 0 :=
    (show ∀ x : F2, x ≠ 1 → x = 0 by decide +kernel) _ (no x hx)
  have p := proper h
  have hi := zero i (by simp [eq])
  exact pair_bits _ _ _ (p b.1) (p d.1) (p e.1)
    (hi.trans (zero j (by simp [eq])).symm) (hi.trans (zero k (by simp [eq])).symm)

theorem prescribed (h : Completes D a c) : Fixed D a := by
  intro i j e u v eq
  exact proper h.1 e ((h.2 _ u).trans ((congrArg (fun x => (x,1)) eq).trans (h.2 _ v).symm))

include sphere g in
theorem necessary (sp : Sparse (lows D)) (h : Completes D a c) :
    ∃ f, Corners.Choice (options D a) f := by
  choose f hf bit using hits h.1
  have p := proper h.1
  refine ⟨f,fun s => Finset.mem_filter.mpr ⟨hf s,(c (f s)).1,?_⟩,?_⟩
  · intro j e v eq
    exact p e ((Prod.ext eq (bit s)).trans (h.2 j v).symm)
  intro s t ne e
  obtain ⟨k,x,y,hk⟩ := large_side sphere g sp ne (hf s) (hf t) e
  exact pair_bits _ _ _ (p e.1) (p x) (p y) ((bit s).trans (bit t).symm)
    (by rw [bit,h.2 k hk])

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit
