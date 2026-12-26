import MettapediaFourColor.LocalPortBridgeParity

/-!
# A single circuit suffices for opening, with an exact test for repair

A partner gives the initial even cover. A second cover from the exterior
matching supplies an exchange through bc, whenever bc is present.
The vertices on that exchange see all the parity tests that can fail.
If the initial cover already omits bc, only the b-to-c return matters.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Bridge
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation Barrier
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} {K A B C L F H : SimpleGraph V} {w : Fin 6 ↪ V}
  {S T : V → Prop} {x y i j k : V}
open GoertzelV24CubicSmallBoundaryCycle GoertzelV24OrbitFaceCyclicOrder
variable [Fintype V] [DecidableRel K.Adj] (g : Geometry K) {z : V → F2} {U : Finset V}

def Clear (A C F : SimpleGraph V) (w : Fin 6 ↪ V) :=
  ∀ i, (diff A C).Reachable (w 2) i → charge F (join C w) i = 0

def ReturnOK (A : SimpleGraph V) (w : Fin 6 ↪ V) :=
  (paths A w).Reachable (w 2) (w 3) → EvenAt (paths A w) (w 2)

def Through (K A C : SimpleGraph V) (w : Fin 6 ↪ V) :=
  Opening K C w ∧ OneCircuit A C (w 2) (w 3)

include g in
theorem direct (h : Hex K w) (p : Partner K F H (w 0) (w 5))
    (off : ¬ (diff F H).Adj (w 2) (w 3)) :
    Opening K (diff F H) w ∧
    (Ready K (K \ join (diff F H) w) ↔ ReturnOK (diff F H) w) := by
  have a := initial g h p
  have o : Opening K (diff F H) w :=
    ⟨a.inside,a.deg,a.ab,a.cd,h.xa,h.bc,h.dy,h.yx,off⟩
  refine ⟨o,?_⟩
  rw [o.criterion g]
  exact ⟨And.right,fun t => ⟨fun i u => initial_even p
    (fun e => u 0 (e ▸ Reachable.refl _)) (fun e => u 5 (e ▸ Reachable.refl _)),t⟩⟩

include g in
theorem exchange (h : Hex K w) (p : Partner K F H (w 0) (w 5))
    (onEdge : (diff F H).Adj (w 2) (w 3)) (b : Opening K B w) :
    Through K (diff F H) (Cut.sew ((diff (diff F H) B).Reachable (w 2)) B (diff F H)) w := by
  have a := initial g h p
  exact ⟨a.force b,a.single g (covered b) onEdge b.missing⟩

include g in
theorem all_exchanges (p : Partner K F H (w 0) (w 5))
    (onEdge : (diff F H).Adj (w 2) (w 3)) :
    ∃ J, Local.Full K J ∧ J.Adj (w 0) (w 5) ∧ J.Adj (w 2) (w 3) ∧
      ∀ C, Through K (diff F H) C w →
        Links (diff F H) C (join C w) J ∧
        (Ready K (K \ join C w) ↔ Clear (diff F H) C J w) := by
  obtain ⟨J,m,u,v,a⟩ := middle p onEdge
  refine ⟨J,m,u,v,fun C t => ?_⟩
  have sub : (J \ join C w) ≤ diff F H \ C := lost m u v a
  exact ⟨links m sub,along g t.1 m sub t.2⟩

include g in
theorem gain (o : Opening K C w) (state : Narrow K z U)
    (ok : Ready K (K \ join C w)) : ∃ q, Better K z q := by
  obtain ⟨a,b⟩ := (o.criterion g).mp ok
  exact o.gain g state a b

variable [DecidableEq V] {D : Data K} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)

include sphere g in
theorem at_face (internal : CubicDualInternallySixConnected K) (state : Residual K (around D) z U)
    (m : K.Dart)
    (len : ShortFaces.size D.toRotationSystem (dartOrbitFace D.toRotationSystem m) = 6) :
    ∃ w, Ordered D m w ∧ Marked D w ∧ (∃ F H, Partner K F H (w 0) (w 5)) ∧
    ∀ F H, Partner K F H (w 0) (w 5) →
      let A := diff F H
      (¬ A.Adj (w 2) (w 3) ∧ Opening K A w ∧ (ReturnOK A w → ∃ q, Better K z q)) ∨
      (A.Adj (w 2) (w 3) ∧ (∃ C, Through K A C w) ∧
        ∃ J, Local.Full K J ∧ J.Adj (w 0) (w 5) ∧ J.Adj (w 2) (w 3) ∧
        ∀ C, Through K A C w → Links A C (join C w) J ∧
          (Clear A C J w → ∃ q, Better K z q)) := by
  obtain ⟨w,M,r,h,_,o⟩ := Barrier.supply g sphere internal m len
  refine ⟨w,r,h,state.singles _ _ h.yx.symm,?_⟩
  intro F H p
  by_cases e : (diff F H).Adj (w 2) (w 3)
  · obtain ⟨J,m',a,b,k⟩ := all_exchanges g p e
    refine .inr ⟨e,⟨_,exchange g h.toHex p e o⟩,J,m',a,b,?_⟩
    exact fun C t => ⟨(k C t).1,fun v => gain g t.1 state.narrow ((k C t).2.mpr v)⟩
  obtain ⟨u,v⟩ := direct g h.toHex p e
  exact .inl ⟨e,u,fun t => gain g u state.narrow (v.mpr t)⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Bridge
