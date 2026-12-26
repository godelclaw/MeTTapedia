import MettapediaFourColor.LocalPortBarrierPentagons

/-!
# The eight vertices around the marked edge of a hexagon

Write the face in order as x a b c d y. The deleted set contains the
neighbours of x and y, including x and y themselves, together with b
and c. The two neighbourhoods are disjoint and neither reaches b or c.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Barrier
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24CubicSmallBoundaryCycle GoertzelV24FaceOrbitIncidence
open GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {K : SimpleGraph V} [DecidableRel K.Adj]
  {A B C S W : Finset V} {x y z : V} {w : Fin 6 ↪ V} (g : Geometry K)
open GoertzelV24OrbitFaceCyclicOrder
variable {D : Data K} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)

structure Hex (K : SimpleGraph V) (w : Fin 6 ↪ V) : Prop where
  xa : K.Adj (w 0) (w 1)
  ab : K.Adj (w 1) (w 2)
  bc : K.Adj (w 2) (w 3)
  cd : K.Adj (w 3) (w 4)
  dy : K.Adj (w 4) (w 5)
  yx : K.Adj (w 5) (w 0)

def ends (w : Fin 6 ↪ V) : Finset V := {w 0,w 5}

def near (K : SimpleGraph V) [DecidableRel K.Adj] (w : Fin 6 ↪ V) :=
  K.neighborFinset (w 0) ∪ K.neighborFinset (w 5)

def patch (K : SimpleGraph V) [DecidableRel K.Adj] (w : Fin 6 ↪ V) :=
  insert (w 2) (insert (w 3) (near K w))

omit [Fintype V] in
@[simp] theorem mem_ends : x ∈ ends w ↔ x = w 0 ∨ x = w 5 := by simp [ends]

@[simp] theorem mem_near : x ∈ near K w ↔ K.Adj (w 0) x ∨ K.Adj (w 5) x := by
  simp [near]

@[simp] theorem mem_patch : x ∈ patch K w ↔ x = w 2 ∨ x = w 3 ∨ x ∈ near K w := by
  simp only [patch,Finset.mem_insert]

omit [Fintype V] [DecidableEq V] in
theorem neq {i j : Fin 6} (w : Fin 6 ↪ V) (h : i ≠ j) : w i ≠ w j :=
  w.injective.ne h

theorem Hex.rim (h : Hex K w) (i : Fin 6) : w i ∈ patch K w := by
  rw [mem_patch,mem_near]
  fin_cases i
  · exact .inr (.inr (.inr h.yx))
  · exact .inr (.inr (.inl h.xa))
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inr h.dy.symm))
  · exact .inr (.inr (.inl h.yx.symm))

theorem Hex.end_sub (h : Hex K w) : ends w ⊆ patch K w := by
  intro x e
  rcases mem_ends.mp e with rfl|rfl
  · exact h.rim _
  · exact h.rim _

theorem Hex.shield (h : Hex K w) : Apart K (ends w) (patch K w)ᶜ := by
  have sub := h.end_sub
  constructor
  · apply Finset.disjoint_left.mpr
    intro x h b
    exact Finset.mem_compl.mp b (sub h)
  intro x y h b e
  apply Finset.mem_compl.mp b
  rw [mem_patch,mem_near]
  rcases mem_ends.mp h with rfl|rfl
  · exact .inr (.inr (.inl e))
  · exact .inr (.inr (.inr e))

include g in
theorem Hex.remote (h : Hex K w) : w 2 ∉ near K w ∧ w 3 ∉ near K w := by
  simp only [mem_near,not_or]
  refine ⟨⟨fun e => g.triangle h.xa h.ab e.symm,fun e => ?_⟩,
    fun e => ?_,fun e => g.triangle h.cd h.dy e⟩
  · exact neq w (by decide : (0 : Fin 6) ≠ 2)
      (g.square h.yx h.xa h.ab e.symm (neq w (by decide)))
  · exact neq w (by decide : (1 : Fin 6) ≠ 3)
      (g.square h.xa h.ab h.bc e.symm (neq w (by decide)))

include g in
theorem Hex.eight (h : Hex K w) : (patch K w).card = 8 := by
  have sep : Disjoint (K.neighborFinset (w 0)) (K.neighborFinset (w 5)) := by
    apply Finset.disjoint_left.mpr
    intro i p q
    exact g.triangle h.yx ((K.mem_neighborFinset _ _).mp p)
      ((K.mem_neighborFinset _ _).mp q).symm
  have t := h.remote g
  have u : w 2 ∉ insert (w 3) (near K w) := by
    rw [Finset.mem_insert,not_or]
    exact ⟨h.bc.ne,t.1⟩
  rw [patch,Finset.card_insert_of_notMem u,Finset.card_insert_of_notMem t.2,
    near,Finset.card_union_of_disjoint sep,degree g,degree g]

include g in
theorem edge_cost (e : K.Adj x y) : cost K {x,y} = 4 := by
  have atEnd {i j : V} (e : K.Adj i j) :
      (K.neighborFinset i \ {i,j}).card = 2 := by
    have eq : K.neighborFinset i \ {i,j} = (K.neighborFinset i).erase j := by
      ext k
      simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton,
        Finset.mem_erase,mem_neighborFinset]
      exact ⟨fun ⟨a,b⟩ => ⟨fun u => b (.inr u),a⟩,
        fun ⟨a,b⟩ => ⟨b,fun h => h.elim b.ne.symm a⟩⟩
    rw [eq,Finset.card_erase_of_mem ((K.mem_neighborFinset _ _).mpr e),degree g]
  have rev : ({y,x} : Finset V) = {x,y} := Finset.pair_comm _ _
  have last := atEnd e.symm
  rw [rev] at last
  rw [sum_exits,Finset.sum_pair e.ne,atEnd e,last]

include g in
theorem Hex.four (h : Hex K w) : cost K (ends w) = 4 := edge_cost g h.yx.symm

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Barrier
