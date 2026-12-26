import MettapediaFourColor.LocalPortBendIncident

/-!
# Where a pentagonal flank can actually occur

The colouring argument with a changed boundary position applies
to abstract exteriors. The full embedded incidence conditions
exclude that position altogether at a heptagon exchange.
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

include sphere g in
theorem turn_at_boundary (f : Figure G v index8 u' net8)
    (turn : Swap (outsideGraph D v) (row b) a c c' x y)
    (adj : (outsideGraph D v).Adj x y)
    (kx : (outsideGraph D v).Adj k x) (ky : (outsideGraph D v).Adj k y)
    (small : ShortFaces.size D.toRotationSystem k = 5)
    (near : k ∈ Set.range (row b)) :
    Spare (outsideGraph D v) (row b) x y k ∧ k ≠ row b 0 ∧ k ≠ row b 3 := by
  have ring := ordered sphere g b f
  have cycle (i : Fin 6) : (outsideGraph D v).Adj (row b i) (row b (i + 1)) := by
    change (outsideGraph D v).Adj (left D (wires b i)) (left D (wires b (i + 1)))
    rw [← ring.order]
    exact outside_link sphere (e := wires b i) (fun h => ring.tip i h.2)
  obtain ⟨le,spare⟩ := four turn (PortRing.planar sphere g ring).divides cycle near adj kx ky
  have cap := budget_outside v k
  have used : 1 ≤ (hidden D v k).card := by
    obtain ⟨i,rfl⟩ := near
    exact consumed b i
  have no (root : k = row b 0 ∨ k = row b 3) : False := by
    have := double sphere g b root
    omega
  exact ⟨spare (by omega),fun e => no (.inl e),fun e => no (.inr e)⟩

include sphere g in
theorem not_on_rim (five : CyclicallyFiveEdgeConnected G)
    (f : Figure G v index8 u' net8) (turn : Swap (outsideGraph D v) (row b) a c c' x y)
    (adj : (outsideGraph D v).Adj x y)
    (seven : ShortFaces.size D.toRotationSystem x = 7)
    (small : ShortFaces.size D.toRotationSystem k = 5)
    (flank : Flank D x y k) : k ∉ Set.range (row b) := by
  intro near
  have ring := ordered sphere g b f
  have disk := (PortRing.planar sphere g ring).divides
  obtain ⟨kx,ky⟩ := incident sphere g ring (offX turn) adj flank
  obtain ⟨_,nt,nb⟩ := turn_at_boundary sphere g b f turn adj kx ky small near
  obtain ⟨i,rfl⟩ := near
  have lost : ∃ e : G.Dart, left D e = row b i ∧
      e.fst ∈ rimSet v ∧ e.snd ∈ rimSet v := by
    obtain ⟨e,he⟩ := Finset.card_pos.mp (consumed b i)
    obtain ⟨h,t⟩ := Finset.mem_filter.mp he
    exact ⟨e,(on_rim _).mp h,t⟩
  have cycle (j : Fin 6) : (outsideGraph D v).Adj (row b j) (row b (j + 1)) := by
    change (outsideGraph D v).Adj (left D (wires b j)) (left D (wires b (j + 1)))
    rw [← ring.order]
    exact outside_link sphere (e := wires b j) (fun h => ring.tip j h.2)
  have both (j) (ed : (outsideGraph D v).Adj (row b i) (row b j)) :
      Touch (outsideGraph D v) x y (row b j) :=
    near_edge sphere g ring small lost (offX turn) (offY turn) adj.ne kx ky ed
      (fun e => offX turn ⟨j,e⟩) (fun e => offY turn ⟨j,e⟩)
  have prev := both (i-1) (by simpa only [sub_add_cancel] using (cycle (i-1)).symm)
  have next := both (i+1) (cycle i)
  have pair : ∀ i : Fin 6, i ≠ 0 → i ≠ 3 → ∃ u : Bool, ∃ j : Fin 3, j ≠ 0 ∧
      ((pos u 0 = i-1 ∧ pos u j = i+1) ∨ (pos u 0 = i+1 ∧ pos u j = i-1)) := by decide
  obtain ⟨u,j,ne,e⟩ := pair i (fun e => nt (congrArg _ e)) (fun e => nb (congrArg _ e))
  have see : Touch (outsideGraph D v) x y (ends (row b) u 0) ∧
      Touch (outsideGraph D v) x y (ends (row b) u j) := by
    simp only [ends,Function.comp_apply]
    rcases e with ⟨s,t⟩|⟨s,t⟩ <;> rw [s,t]
    · exact ⟨prev,next⟩
    exact ⟨next,prev⟩
  obtain ⟨_,m,keep,src,dst⟩ := adj
  obtain ⟨r,R,zero⟩ := index src (show (Dual.rim D x).card = 7 from seven)
  have wheel := extract sphere g ring five (offX turn) src keep R
  have base : (outer D ∘ r) 0 = y := (congrArg (outer D) zero).trans dst
  rcases (show ∀ u a : Bool, u = a ∨ u = !a by decide) u a with e|e
  · subst u; exact cannot_touch turn disk wheel base ne see.1 see.2
  subst u
  exact cannot_touch turn.rev disk wheel base ne see.1 see.2


end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Bend
