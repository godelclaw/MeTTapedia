import MettapediaFourColor.FanMixedPairRepair

/-!
# The reflected mixed source retains the same whole exterior

Reflecting the four-petal path reverses its paired vertices, exchanges
the two ends, and reverses hats and free ports. Geometric separation is
transported directly from the original collar. No reflected closing turn,
new planar exterior or favourable component relation is assumed.
-/

namespace FourColor.FanReflectedMixedRepair

open Color SimpleGraph PairedFanReconstruction FanMixedPairRepair KempeBoundaryOrder
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate

variable {W : Type*} {H : SimpleGraph W}

def petalReflect (p : Petal 2) : Petal 2 := (p.1.rev,!p.2)

def vertexReflect : Vertex W 2 → Vertex W 2
  | .inl v => .inl v
  | .inr none => .inr none
  | .inr (some p) => .inr (some (petalReflect p))

theorem vertexReflect_involutive : Function.Involutive (vertexReflect (W := W)) := by
  rintro (v | (_ | ⟨i,l⟩))
  · rfl
  · rfl
  · simp [vertexReflect,petalReflect]

theorem attachment_reflected (port : Fin 8 → W) (p : Petal 2) (v : W) :
    v ∈ attachments ((port ∘ reflect) 0) ((port ∘ reflect) 2)
        ((port ∘ reflect) ∘ hats) ((port ∘ reflect) ∘ frees) p ↔
      v ∈ attachments (port 0) (port 2) (port ∘ hats) (port ∘ frees) (petalReflect p) := by
  rcases p with ⟨i,l⟩
  fin_cases i <;> cases l <;>
    simp [attachments,petalReflect,reflect,hats,frees]

theorem row_reflected (p q : Petal 2) : row (petalReflect p) (petalReflect q) ↔ row p q := by
  exact (by decide +kernel : ∀ p q : Petal 2,
    row (petalReflect p) (petalReflect q) ↔ row p q) p q

/-- The reflection fixes every vertex of the entire exterior. -/
def iso (port : Fin 8 → W) :
    FanMixedPairRepair.graph (H := H) (port ∘ reflect) ≃g
      FanMixedPairRepair.graph (H := H) port where
  toFun := vertexReflect
  invFun := vertexReflect
  left_inv := vertexReflect_involutive
  right_inv := vertexReflect_involutive
  map_rel_iff' := by
    rintro (u | (_ | p)) (v | (_ | q))
    · rfl
    · change (u = port 0 ∨ u = port 1 ∨ u = port 2) ↔
        (u = port 2 ∨ u = port 1 ∨ u = port 0)
      tauto
    · exact (attachment_reflected port q u).symm
    · change (v = port 0 ∨ v = port 1 ∨ v = port 2) ↔
        (v = port 2 ∨ v = port 1 ∨ v = port 0)
      tauto
    · rfl
    · rfl
    · exact (attachment_reflected port p v).symm
    · rfl
    · exact row_reflected p q

def source : Fin 8 → Color := ![c2,c1,c2,c0,c3,c0,c1,c0]

/-- The missing orientation of the mixed source uses at most three
actual switches on the original whole exterior graph. -/
theorem repair_of_separation (port : Fin 8 → W)
    (separate : KempeBoundaryOrder.Separation (H := H) (α := Color) port)
    (edges : ∀ i : Fin 8, H.Adj (port i) (port (i+1)))
    (C : H.Coloring Color) (initial : ∀ i, C (port i) = source i) :
    ∃ D : H.Coloring Color, ∃ h : History C D,
      h.length ≤ 3 ∧ FanMixedPairRepair.Complete port D := by
  have same (i : Fin 8) : C ((port ∘ reflect) i) = frame 0 i := by
    rw [Function.comp_apply,initial]
    exact (by decide +kernel : ∀ i : Fin 8, source (reflect i) = frame 0 i) i
  obtain ⟨D,h,len,F,outside⟩ := FanMixedPairRepair.repair_of_separation (port ∘ reflect)
    (reflected separate) (reflected_edges edges) C same
  let e := iso (H := H) port
  refine ⟨D,h,len,.mk (fun v => F (e.symm v))
    (fun edge => F.valid (e.symm.map_rel_iff.mpr edge)),?_⟩
  intro v
  exact outside v

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {data : Data G}

/-- The original collar supplies reflected separation on the same field. -/
theorem repair (s : FacialComponentBoundary.Collar H data 8)
    (cyclic : data.IsVertexwiseCyclic) (connected : G.Connected)
    (planar : (SimpleGraphBridge.rotationHypermap data).Planar)
    (edges : ∀ i : Fin 8, H.Adj (s.port i) (s.port (i+1)))
    (C : H.Coloring Color) (initial : ∀ i, C (s.port i) = source i) :
    ∃ D : H.Coloring Color, ∃ h : History C D,
      h.length ≤ 3 ∧ FanMixedPairRepair.Complete s.port D :=
  repair_of_separation s.port (of_collar s cyclic connected planar) edges C initial

end FourColor.FanReflectedMixedRepair
