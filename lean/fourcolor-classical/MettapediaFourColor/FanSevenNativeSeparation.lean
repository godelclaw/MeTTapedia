import MettapediaFourColor.FanMixedPairRepair

/-!
# The original seven-neighbour star supplies eight-port separation

Omitting any one of the five inner boundary ports matches all remaining
ports monotonically to the original hub's seven neighbours. Each arm is
an identity or one core edge. Four selected ports always leave such an
omission. Two exterior paths with alternating endpoints therefore extend
to disjoint paths with alternating endpoints at the original hub.

This geometric law uses the original spherical rotation and actual whole
component paths. A separately constructed exterior cone is unnecessary.
-/

namespace FourColor.FanSevenNativeSeparation

open SimpleGraph PairedFanReconstruction FanMixedPairRepair
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation

variable {W : Type} {H : SimpleGraph W} (port : Fin 8 → W)

abbrev Full := FanMixedPairRepair.graph (H := H) port
abbrev Outside := {v : Vertex W 2 // v ≠ .inr none}
abbrev exterior := (Full (H := H) port).induce {v | v ≠ .inr none}

def rim : Fin 7 → Vertex W 2 :=
  ![.inl (port 0),.inl (port 1),.inl (port 2),
    .inr (some (0,false)),.inr (some (0,true)),
    .inr (some (1,false)),.inr (some (1,true))]

theorem rim_ne_hub (i : Fin 7) : rim port i ≠ .inr none := by
  fin_cases i <;> simp [rim]

theorem rim_injective (injective : Function.Injective port) : Function.Injective (rim port) := by
  intro i j same
  fin_cases i <;> fin_cases j <;> simp_all [rim,injective.eq_iff]

theorem rim_not_outer (i : Fin 7) (inner : 3 ≤ i.val) (w : W) :
    rim port i ≠ .inl w := by
  fin_cases i <;> simp_all [rim]

abbrev lift (w : W) : Outside (W := W) := ⟨.inl w,by simp⟩
abbrev rimOutside (i : Fin 7) : Outside (W := W) := ⟨rim port i,rim_ne_hub port i⟩

abbrev inclusion : H →g exterior (H := H) port where
  toFun := lift
  map_rel' := fun edge => edge

theorem hub_adjacent (i : Fin 7) : (Full (H := H) port).Adj (.inr none) (rim port i) := by
  fin_cases i <;> simp [Full,graph,target,rim]

def drop (omitted : Fin 5) (q : Fin 8) : Fin 7 :=
  ⟨if q.val < omitted.val + 3 then q.val else q.val - 1,by
    have := omitted.isLt
    have := q.isLt
    split_ifs <;> omega⟩

theorem drop_strict (o : Fin 5) (u v : Fin 8)
    (_hu : u.val ≠ o.val + 3) (hv : v.val ≠ o.val + 3) (before : u < v) :
    drop o u < drop o v := by
  change (if u.val < o.val + 3 then u.val else u.val - 1) <
    (if v.val < o.val + 3 then v.val else v.val - 1)
  split_ifs <;> omega

theorem missing (u x v y : Fin 8) :
    ∃ o : Fin 5, u.val ≠ o.val + 3 ∧ x.val ≠ o.val + 3 ∧
      v.val ≠ o.val + 3 ∧ y.val ≠ o.val + 3 := by
  exact (by decide +kernel : ∀ u x v y : Fin 8,
    ∃ o : Fin 5, u.val ≠ o.val + 3 ∧ x.val ≠ o.val + 3 ∧
      v.val ≠ o.val + 3 ∧ y.val ≠ o.val + 3) u x v y

set_option maxHeartbeats 1600000 in
-- Expand the 35 symbolic core-arm cases while retaining the arbitrary exterior.
theorem arm_options (o : Fin 5) (q : Fin 8) (avoids : q.val ≠ o.val + 3) :
    rim port (drop o q) = .inl (port q) ∨
      (3 ≤ (drop o q).val ∧ (Full (H := H) port).Adj (rim port (drop o q)) (.inl (port q))) := by
  fin_cases o <;> fin_cases q <;>
    simp_all [drop,rim,Full,graph,target,attachments,hats,frees]

theorem arm (o : Fin 5) (q : Fin 8) (avoids : q.val ≠ o.val + 3) :
    ∃ p : (exterior (H := H) port).Walk (rimOutside port (drop o q)) (lift (port q)),
      ∀ z ∈ p.support, z.val = .inl (port q) ∨
        (3 ≤ (drop o q).val ∧ z.val = rim port (drop o q)) := by
  rcases arm_options (H := H) port o q avoids with same | ⟨inner,edge⟩
  · have eq : rimOutside port (drop o q) = lift (port q) := Subtype.ext same
    rw [eq]
    refine ⟨.nil,?_⟩
    intro z hz
    have eq : z = lift (port q) := by simpa only [Walk.support_nil,List.mem_singleton] using hz
    subst z
    exact Or.inl rfl
  · have step : (exterior (H := H) port).Adj
        (rimOutside port (drop o q)) (lift (port q)) := edge
    let p : (exterior (H := H) port).Walk (rimOutside port (drop o q)) (lift (port q)) :=
      .cons step .nil
    refine ⟨p,?_⟩
    intro z hz
    change z ∈ [rimOutside port (drop o q),lift (port q)] at hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact Or.inr ⟨inner,rfl⟩
    · have eq : z = lift (port q) := List.mem_singleton.mp hz
      subst z
      exact Or.inl rfl

def Support (o : Fin 5) {u v : Fin 8} (p : H.Walk (port u) (port v))
    (z : Outside (W := W)) : Prop :=
  (∃ w ∈ p.support, z.val = .inl w) ∨
    (3 ≤ (drop o u).val ∧ z.val = rim port (drop o u)) ∨
    (3 ≤ (drop o v).val ∧ z.val = rim port (drop o v))

theorem augment (o : Fin 5) {u v : Fin 8}
    (hu : u.val ≠ o.val + 3) (hv : v.val ≠ o.val + 3)
    (p : H.Walk (port u) (port v)) :
    ∃ P : (exterior (H := H) port).Walk (rimOutside port (drop o u)) (rimOutside port (drop o v)),
      ∀ z ∈ P.support, Support port o p z := by
  obtain ⟨A,hA⟩ := arm (H := H) port o u hu
  obtain ⟨B,hB⟩ := arm (H := H) port o v hv
  refine ⟨A.append ((p.map (inclusion (H := H) port)).append B.reverse),?_⟩
  intro z hz
  rw [Walk.mem_support_append_iff,Walk.mem_support_append_iff,
    Walk.support_reverse,List.mem_reverse] at hz
  rcases hz with hz | hz | hz
  · rcases hA z hz with eq | h
    · exact Or.inl ⟨port u,p.start_mem_support,eq⟩
    · exact Or.inr (Or.inl h)
  · rw [Walk.support_map] at hz
    obtain ⟨w,hw,eq⟩ := List.mem_map.mp hz
    exact Or.inl ⟨w,hw,(congrArg Subtype.val eq).symm⟩
  · rcases hB z hz with eq | h
    · exact Or.inl ⟨port v,p.end_mem_support,eq⟩
    · exact Or.inr (Or.inr h)

theorem support_outer (o : Fin 5) {u v : Fin 8} (p : H.Walk (port u) (port v))
    (w : W) (h : Support port o p (lift w)) : w ∈ p.support := by
  rcases h with ⟨x,hx,eq⟩ | ⟨inner,eq⟩ | ⟨inner,eq⟩
  · exact (Sum.inl.inj eq) ▸ hx
  · exact False.elim (rim_not_outer port _ inner w eq.symm)
  · exact False.elim (rim_not_outer port _ inner w eq.symm)

variable [Fintype W] [DecidableEq W] [DecidableRel H.Adj]
  (data : Data (Full (H := H) port))

def hubCollar (injective : Function.Injective port)
    (turns : ∀ i j : Fin 7, i.val + 1 = j.val →
      data.toRotationSystem.phi ⟨(rim port i,.inr none),(hub_adjacent port i).symm⟩ =
        ⟨(.inr none,rim port j),hub_adjacent port j⟩) :
    FacialComponentBoundary.Collar (exterior (H := H) port) data 7 where
  centre := .inr none
  read := ⟨Subtype.val,fun h => h⟩
  read_injective := Subtype.val_injective
  outside := fun v => v.property
  port := rimOutside port
  port_injective := fun _ _ eq => rim_injective port injective (congrArg Subtype.val eq)
  edge := hub_adjacent port
  turn := turns

theorem separation (injective : Function.Injective port)
    (cyclic : data.IsVertexwiseCyclic) (connected : (Full (H := H) port).Connected)
    (planar : (SimpleGraphBridge.rotationHypermap data).Planar)
    (turns : ∀ i j : Fin 7, i.val + 1 = j.val →
      data.toRotationSystem.phi ⟨(rim port i,.inr none),(hub_adjacent port i).symm⟩ =
        ⟨(.inr none,rim port j),hub_adjacent port j⟩) :
    KempeBoundaryOrder.Separation (H := H) (α := Color) port := by
  intro C a b c d apart K L u x v y ux xv vy mu mv mx my
  obtain ⟨p,hp⟩ := FacialComponentBoundary.component_walk C a b K mu mv
  obtain ⟨q,hq⟩ := FacialComponentBoundary.component_walk C c d L mx my
  have disjoint : ∀ w ∈ q.support, w ∉ p.support := by
    intro w hw hw'
    exact apart (C w) (C.mem_bicoloredSet_of_mem_kempeComponentSet (hp w hw'))
      (C.mem_bicoloredSet_of_mem_kempeComponentSet (hq w hw))
  obtain ⟨o,hu,hx,hv,hy⟩ := missing u x v y
  obtain ⟨P,hP⟩ := augment port o hu hv p
  obtain ⟨Q,hQ⟩ := augment port o hx hy q
  have dux := drop_strict o u x hu hx ux
  have dxv := drop_strict o x v hx hv xv
  have dvy := drop_strict o v y hv hy vy
  apply (hubCollar port data injective turns).paths cyclic connected planar
    (drop o u) (drop o x) (drop o v) (drop o y) dux dxv dvy P Q
  intro z hz hz'
  cases vertex : z.val with
  | inl w =>
    have eq : z = lift w := Subtype.ext vertex
    subst z
    exact disjoint w (support_outer port o q w (hQ _ hz))
      (support_outer port o p w (hP _ hz'))
  | inr core =>
    have left := hP z hz'
    have right := hQ z hz
    rcases left with ⟨w,_,eq⟩ | ⟨_,eq⟩ | ⟨_,eq⟩
    · rw [vertex] at eq
      contradiction
    · rcases right with ⟨w,_,same⟩ | ⟨_,same⟩ | ⟨_,same⟩
      · rw [vertex] at same
        contradiction
      · exact (ne_of_lt dux) (rim_injective port injective (eq.symm.trans same))
      · exact (ne_of_lt (dux.trans (dxv.trans dvy)))
          (rim_injective port injective (eq.symm.trans same))
    · rcases right with ⟨w,_,same⟩ | ⟨_,same⟩ | ⟨_,same⟩
      · rw [vertex] at same
        contradiction
      · exact (ne_of_lt dxv) (rim_injective port injective (same.symm.trans eq))
      · exact (ne_of_lt dvy) (rim_injective port injective (eq.symm.trans same))

end FourColor.FanSevenNativeSeparation
