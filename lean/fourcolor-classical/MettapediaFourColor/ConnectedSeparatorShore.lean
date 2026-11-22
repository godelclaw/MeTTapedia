import MettapediaFourColor.CliqueShoreGeometry

/-!
# Connected interfaces supply connected induced shores

An interface need not be a clique. Excursions through the opposite shore
can be replaced by actual paths in the connected interface. This applies
in particular to separating quadrilaterals, while retaining every shore
vertex and edge.
-/
namespace FourColor.ConnectedSeparatorShore

open SimpleGraph

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  (left right : Finset V) (cover : left ∪ right = Finset.univ)
  (noCross : ∀ u v, u ∈ left → u ∉ right → v ∈ right → v ∉ left → ¬ G.Adj u v)

include cover noCross in
theorem connected_left (ambient : G.Connected)
    (boundary : (G.induce ((left ∩ right : Finset V) : Set V)).Connected) :
    (G.induce (left : Set V)).Connected := by
  let root : ↥((left ∩ right : Finset V) : Set V) := Classical.choice boundary.nonempty
  have bl : root.val ∈ left := (Finset.mem_inter.mp root.property).1
  let toLeft : (G.induce ((left ∩ right : Finset V) : Set V)) →g G.induce (left : Set V) := {
    toFun := fun v => ⟨v.val,(Finset.mem_inter.mp v.property).1⟩
    map_rel' := fun edge => edge }
  have boundaryPath (v : V) (vl : v ∈ left) (vr : v ∈ right) :
      (G.induce (left : Set V)).Reachable ⟨v,vl⟩ ⟨root.val,bl⟩ :=
    (boundary ⟨v,Finset.mem_inter.mpr ⟨vl,vr⟩⟩ root).map toLeft
  have covered (v : V) : v ∈ left ∨ v ∈ right := by
    rw [← Finset.mem_union,cover]
    exact Finset.mem_univ v
  let retract (v : V) : ↥(left : Set V) := if h : v ∈ left then ⟨v,h⟩ else ⟨root.val,bl⟩
  have step {u v : V} (edge : G.Adj u v) :
      (G.induce (left : Set V)).Reachable (retract u) (retract v) := by
    by_cases ul : u ∈ left
    · by_cases vl : v ∈ left
      · apply Adj.reachable
        simpa only [induce_adj,retract,dite_eq_left ul,dite_eq_left vl] using edge
      · have vr := (covered v).resolve_left vl
        have ur : u ∈ right := by
          by_contra absent
          exact noCross u v ul absent vr vl edge
        simpa only [retract,dite_eq_left ul,dite_eq_right vl] using boundaryPath u ul ur
    · have ur := (covered u).resolve_left ul
      by_cases vl : v ∈ left
      · have vr : v ∈ right := by
          by_contra absent
          exact noCross v u vl absent ur ul edge.symm
        simpa only [retract,dite_eq_right ul,dite_eq_left vl] using (boundaryPath v vl vr).symm
      · simp only [retract,dite_eq_right ul,dite_eq_right vl]
        exact .rfl
  have path {u v : V} (walk : G.Walk u v) :
      (G.induce (left : Set V)).Reachable (retract u) (retract v) := by
    induction walk with
    | nil => exact .rfl
    | cons edge _ ih => exact (step edge).trans ih
  let : Nonempty ↥(left : Set V) := ⟨⟨root.val,bl⟩⟩
  refine ⟨fun u v => ?_⟩
  obtain ⟨walk⟩ := ambient u.val v.val
  have first : retract u.val = u := dite_eq_left u.property
  have last : retract v.val = v := dite_eq_left v.property
  exact first ▸ last ▸ path walk

include cover noCross in
theorem connected_both (ambient : G.Connected)
    (boundary : (G.induce ((left ∩ right : Finset V) : Set V)).Connected) :
    (G.induce (left : Set V)).Connected ∧ (G.induce (right : Set V)).Connected := by
  refine ⟨connected_left G left right cover noCross ambient boundary,?_⟩
  apply connected_left G right left (by simpa only [Finset.union_comm] using cover)
    (fun u v ur ul vl vr edge => noCross v u vl vr ur ul edge.symm) ambient
  rw [Finset.inter_comm]
  exact boundary

end
end FourColor.ConnectedSeparatorShore
