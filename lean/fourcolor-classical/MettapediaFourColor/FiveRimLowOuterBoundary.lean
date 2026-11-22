import MettapediaFourColor.FiveRimLowOuterWheel
import MettapediaFourColor.MatchedWheelFacialNormalization
import MettapediaFourColor.RotationStarArc

/-!
# Connected open boundary after absorbing an outer four-star

The selected actual stars have degree at least four. Their external arcs
connect the shared free attachments, including the two endpoints beside
the selected four-star. Exact annular incidence keeps each arc outside the
contracted cluster. Every open boundary vertex reaches these same free
vertices, supplying the planar joint quotient's connected boundary.
-/
namespace FourColor.FiveRimLowOuterBoundary
open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
open Fin.NatCast Fin.CommRing

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

theorem selected_next {m : ℕ} (i : Fin (2 * m + 6))
    (member : i ∈ EvenWheelAlternatingPorts.selected m) :
    i + 1 ∉ EvenWheelAlternatingPorts.selected m :=
  EvenWheelAlternatingPorts.selected_next m i member

variable {m : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (d : G.Dart) (cyclic : rotation.IsVertexwiseCyclic)
  (arity : G.degree d.fst = 2 * m + 6) (tri : Triangular rotation)
  (five : ∀ i : Fin (2 * m + 6), G.degree (PuncturedStarReturns.rim rotation d i) = 5)
  (chordless : ∀ i j : Fin (2 * m + 6),
    G.Adj (PuncturedStarReturns.rim rotation d i) (PuncturedStarReturns.rim rotation d j) →
      j = i - 1 ∨ j = i + 1)
  (sphere : SphericalSixStarSupply.Sphere G rotation)
  (minimum : ∀ v, v ≠ d.fst → 4 ≤ G.degree v)
  (ceiling : ∀ v, v ≠ d.fst → G.degree v ≤ 6)
  (exception : G.degree (FiveRimAnnulus.boundary rotation d cyclic arity tri 0) = 4)
  (ordinary : ∀ i : Fin (2 * m + 6), i ≠ 0 →
    5 ≤ G.degree (FiveRimAnnulus.boundary rotation d cyclic arity tri i))

local notation "A" => PuncturedStarReturns.rim rotation d (n := 2 * m + 1)
local notation "B" => FiveRimAnnulus.boundary rotation d cyclic arity tri (n := 2 * m + 1)
local notation "P" => FiveRimLowOuterWheel.occurrence rotation d cyclic arity tri
  five chordless sphere minimum ceiling exception ordinary

def boundary : Set V := JointWheelExterior.boundary (CoreWheelRemote.family P) ()
local notation "W" => boundary rotation d cyclic arity tri five
  chordless sphere minimum ceiling exception ordinary

def freeVertex (i : Fin (2 * m + 6)) : W :=
  ⟨(P).free i,(P).free_not_cluster i,(P).petal i,(P).petal_mem_cluster i,(P).free_adj i⟩

def hatBase (i : Fin (2 * m + 6)) : G.Dart :=
  ⟨(B i,A i),(FiveRimAnnulus.outer_last rotation d cyclic arity tri five i).1⟩

abbrev star (i : Fin (2 * m + 6)) (k : ℕ) := RotationStarArc.point rotation
  (hatBase rotation d cyclic arity tri five i) k

omit [DecidableEq V] in
theorem star_first (i : Fin (2 * m + 6)) :
    star rotation d cyclic arity tri five i 1 = B (i - 1) := by
  simpa only [star,RotationStarArc.point,WheelNeighborhood.around,pow_one,hatBase] using
    congrArg (fun a : G.Dart => a.snd)
      (FiveRimAnnulus.outer_last rotation d cyclic arity tri five i).2.2

omit [DecidableEq V] in
theorem star_last (i : Fin (2 * m + 6)) :
    star rotation d cyclic arity tri five i (G.degree (B i) - 1) = A (i + 1) := by
  have previous := FacialStarCompletion.pow_pred rotation cyclic
    (hatBase rotation d cyclic arity tri five i)
  change (rotation.vertexRotation ^ (G.degree (B i) - 1))
    (hatBase rotation d cyclic arity tri five i) =
      rotation.vertexRotation.symm (hatBase rotation d cyclic arity tri five i) at previous
  have closing := (FiveRimAnnulus.outer_middle rotation d cyclic arity tri five i).2.2
  change rotation.vertexRotation
    ⟨(B i,A (i + 1)),(FiveRimAnnulus.outer_middle rotation d cyclic arity tri five i).1⟩ =
      hatBase rotation d cyclic arity tri five i at closing
  change ((rotation.vertexRotation ^ (G.degree (B i) - 1))
    (hatBase rotation d cyclic arity tri five i)).snd = _
  rw [previous,← closing,Equiv.symm_apply_apply]

omit [DecidableEq V] in
include minimum in
theorem star_before_last (i : Fin (2 * m + 6)) :
    star rotation d cyclic arity tri five i (G.degree (B i) - 2) = B (i + 1) := by
  have lower := minimum (B i)
    (FiveRimAnnulus.boundary_ne_hub rotation d cyclic arity tri five i)
  have last := star_last rotation d cyclic arity tri five i
  have corner := FiveRimAnnulus.outer_first rotation d cyclic arity tri five i
  have step : rotation.vertexRotation (WheelNeighborhood.around rotation
      (hatBase rotation d cyclic arity tri five i) (G.degree (B i) - 2)) =
      ⟨(B i,A (i + 1)),corner.2.1⟩ := by
    rw [WheelNeighborhood.around_step]
    have index : G.degree (B i) - 2 + 1 = G.degree (B i) - 1 := by omega
    rw [index]
    apply Dart.ext
    exact Prod.ext (WheelNeighborhood.around_fst _ _ _) last
  have same := rotation.vertexRotation.injective (step.trans corner.2.2.symm)
  have value := congrArg (fun a : G.Dart => a.snd) same
  exact value

theorem interior_boundary (i : Fin (2 * m + 6)) (chosen : i ∈ EvenWheelAlternatingPorts.selected m)
    (k : ℕ) (lower : 1 ≤ k) (upper : k + 1 < G.degree (B i)) :
    star rotation d cyclic arity tri five i k ∈ W := by
  let x := star rotation d cyclic arity tri five i k
  have edge : G.Adj (B i) x := by
    have actual := (WheelNeighborhood.around rotation
      (hatBase rotation d cyclic arity tri five i) k).adj
    rw [WheelNeighborhood.around_fst] at actual
    exact actual
  have outside : ∀ j : Fin (2 * m + 6), x ≠ A j := by
    intro j equal
    have atRim : G.Adj (B i) (A j) := equal ▸ edge
    rcases (FiveRimLowerFourReturns.rim_incidence rotation d cyclic arity tri
      five chordless sphere minimum ceiling i j).mp atRim with same | next
    · have impossible := RotationStarArc.point_injective rotation
        (hatBase rotation d cyclic arity tri five i) cyclic
        (show k < G.degree (B i) by omega) (show 0 < G.degree (B i) by omega)
        (equal.trans (congrArg A same))
      omega
    · have impossible := RotationStarArc.point_injective rotation
        (hatBase rotation d cyclic arity tri five i) cyclic
        (show k < G.degree (B i) by omega)
        (show G.degree (B i) - 1 < G.degree (B i) by omega)
        ((equal.trans (congrArg A next)).trans
          (star_last rotation d cyclic arity tri five i).symm)
      omega
  have hat : B i ∈ (P).hats := ⟨i,chosen,rfl⟩
  have notCluster : x ∉ (P).cluster := by
    intro member
    exact (P).rigid_independent ((P).hat_mem_cluster hat) member
      ((P).hat_ne_petal _ hat) outside edge
  exact ⟨notCluster,B i,(P).hat_mem_cluster hat,edge⟩

theorem consecutive_free (i : Fin (2 * m + 6)) :
    (G.induce W).Reachable (freeVertex rotation d cyclic arity tri five
      chordless sphere minimum ceiling exception ordinary i)
      (freeVertex rotation d cyclic arity tri five
        chordless sphere minimum ceiling exception ordinary (i + 1)) := by
  by_cases chosen : i ∈ EvenWheelAlternatingPorts.selected m
  · have room := minimum (B i)
      (FiveRimAnnulus.boundary_ne_hub rotation d cyclic arity tri five i)
    have path := RotationStarArc.reachable rotation tri
      (hatBase rotation d cyclic arity tri five i) W 1 (G.degree (B i) - 2) (by omega)
      (fun k lower upper => interior_boundary rotation d cyclic arity tri five
        chordless sphere minimum ceiling exception ordinary
        i chosen k lower (by omega))
    have first : (P).free i = B (i - 1) := by
      change B (EvenWheelAlternatingPorts.freeIndex m i) = _
      rw [EvenWheelAlternatingPorts.freeIndex,ite_eq_left chosen]
    have last : (P).free (i + 1 : Fin (2 * m + 6)) = B (i + 1) := by
      change B (EvenWheelAlternatingPorts.freeIndex m (i + 1)) = _
      rw [EvenWheelAlternatingPorts.freeIndex,ite_eq_right (selected_next i chosen)]
    simpa only [star_first,star_before_last rotation d cyclic arity tri five minimum,
      freeVertex,first,last] using path
  · have same := FiveRimLowOuterWheel.shared_free rotation d cyclic arity tri five
      chordless sphere minimum ceiling exception ordinary
      i chosen
    have equal : freeVertex rotation d cyclic arity tri five
      chordless sphere minimum ceiling exception ordinary i =
        freeVertex rotation d cyclic arity tri five
          chordless sphere minimum ceiling exception ordinary (i + 1) := Subtype.ext same
    rw [equal]

theorem free_to_free (i j : Fin (2 * m + 6)) :
    (G.induce W).Reachable (freeVertex rotation d cyclic arity tri five
      chordless sphere minimum ceiling exception ordinary i)
      (freeVertex rotation d cyclic arity tri five
        chordless sphere minimum ceiling exception ordinary j) := by
  have go : ∀ k (bound : k < 2 * m + 6), (G.induce W).Reachable
      (freeVertex rotation d cyclic arity tri five
        chordless sphere minimum ceiling exception ordinary 0)
      (freeVertex rotation d cyclic arity tri five
        chordless sphere minimum ceiling exception ordinary ⟨k,bound⟩) := by
    intro k
    induction k with
    | zero => intro bound; exact .refl _
    | succ k ih =>
      intro bound
      have prior := ih (by omega)
      have step := consecutive_free rotation d cyclic arity tri five
        chordless sphere minimum ceiling exception ordinary
        (⟨k,by omega⟩ : Fin (2 * m + 6))
      have index : (⟨k,by omega⟩ : Fin (2 * m + 6)) + 1 = ⟨k + 1,bound⟩ := by
        apply Fin.ext
        simp only [Fin.val_add,Fin.val_one,Nat.mod_eq_of_lt bound]
      rw [index] at step
      exact prior.trans step
  exact (go i.val i.isLt).symm.trans (go j.val j.isLt)

theorem hat_neighbor_to_free (i : Fin (2 * m + 6))
    (chosen : i ∈ EvenWheelAlternatingPorts.selected m)
    (v : W) (edge : G.Adj (B i) v.val) :
    (G.induce W).Reachable v
      (freeVertex rotation d cyclic arity tri five
        chordless sphere minimum ceiling exception ordinary i) := by
  obtain ⟨k,bound,same⟩ := FacialStarCompletion.covers rotation cyclic
    (hatBase rotation d cyclic arity tri five i) (⟨(B i,v.val),edge⟩ : G.Dart) rfl
  have value : star rotation d cyclic arity tri five i k = v.val :=
    congrArg (fun a : G.Dart => a.snd) same
  have lower : 1 ≤ k := by
    by_contra small
    have zero : k = 0 := by omega
    have equal : v.val = A i := value.symm.trans (by rw [zero]; rfl)
    exact v.property.1 (equal ▸ (P).petal_mem_cluster i)
  have upper : k + 1 < G.degree (B i) := by
    by_contra large
    have last : k = G.degree (B i) - 1 := by
      change k < G.degree (B i) at bound
      omega
    have equal : v.val = A (i + 1) := value.symm.trans
      (by rw [last]; exact star_last rotation d cyclic arity tri five i)
    exact v.property.1 (equal ▸ (P).petal_mem_cluster (i + 1 : Fin (2 * m + 6)))
  have path := RotationStarArc.reachable rotation tri (hatBase rotation d cyclic arity tri five i)
    W 1 k lower (fun p hp upperP => interior_boundary rotation d cyclic arity tri five
      chordless sphere
      minimum ceiling exception ordinary i chosen p hp (by omega))
  have first : (P).free i = B (i - 1) := by
    change B (EvenWheelAlternatingPorts.freeIndex m i) = _
    rw [EvenWheelAlternatingPorts.freeIndex,ite_eq_left chosen]
  simpa only [star_first,value,freeVertex,first] using path.symm

theorem connected : (G.induce W).Connected := by
  let root := freeVertex rotation d cyclic arity tri five
    chordless sphere minimum ceiling exception ordinary 0
  have reach (v : W) : (G.induce W).Reachable v root := by
    obtain ⟨u,member,edge⟩ := v.property.2
    rcases member with core | hat
    · rcases core with hub | ⟨i,rim⟩
      · rw [hub] at edge
        obtain ⟨i,same⟩ := ((P).hub_adj _).mp edge
        exact (v.property.1 (same ▸ (P).petal_mem_cluster i)).elim
      · rw [rim] at edge
        have away : v.val ≠ (P).hub := fun same =>
          v.property.1 (same ▸ (P).hub_mem_cluster)
        have outside : ∀ j, v.val ≠ (P).petal j := fun j same =>
          v.property.1 (same ▸ (P).petal_mem_cluster j)
        rcases (P).attachments i v.val edge away outside with hat | same
        · exact (v.property.1 ((P).hat_mem_cluster hat)).elim
        · have equal : v = freeVertex rotation d cyclic arity tri five
            chordless sphere minimum ceiling exception ordinary i :=
            Subtype.ext same
          rw [equal]
          exact free_to_free rotation d cyclic arity tri five
            chordless sphere minimum ceiling exception ordinary i 0
    · obtain ⟨i,chosen,same⟩ := hat
      rw [same] at edge
      exact (hat_neighbor_to_free rotation d cyclic arity tri five
        chordless sphere minimum ceiling exception ordinary
        i chosen v edge).trans
          (free_to_free rotation d cyclic arity tri five
            chordless sphere minimum ceiling exception ordinary i 0)
  exact {nonempty := ⟨root⟩,preconnected := fun v w => (reach v).trans (reach w).symm}

end
end FourColor.FiveRimLowOuterBoundary
