import MettapediaFourColor.PortedSphereData

/-!
# Inserting independent certified disks into one mesh

Each cap meets the ordered cycle supplied by the mesh. The resulting
graph retains actual vertices of every piece; a port is not a marginal
set of possible colours. Cyclic-star transport is independent of colouring.
-/

namespace FourColor.PortedSphereAssembly

open SimpleGraph AnnularCapData PortedSphereData
set_option backward.isDefEq.respectTransparency false

abbrev CapData := AnnularCapData.Certified
variable (M : PortedSphereData.Certified) (T : Port → CapData)

abbrev CapVertex := (p : Port) × Fin (T p).size
abbrev Vertex := Core M.toRaw ⊕ CapVertex T

def adjacent : Vertex M T → Vertex M T → Prop
  | .inl u,.inl v => v ∈ M.inner u
  | .inl u,.inr ⟨p,v⟩ | .inr ⟨p,v⟩,.inl u =>
      ∃ c : Column, u = M.ring p c ∧ (T p).attach false v c
  | .inr ⟨p,u⟩,.inr ⟨q,v⟩ =>
      if h : p = q then (T q).graph.Adj (h ▸ u) v else False

instance : DecidableRel (adjacent M T) := by
  rintro (u | ⟨p,u⟩) (v | ⟨q,v⟩) <;> dsimp only [adjacent] <;> infer_instance

theorem adjacent_symm : ∀ u v, adjacent M T u v → adjacent M T v u := by
  rintro (u | ⟨p,u⟩) (v | ⟨q,v⟩) edge
  · exact M.innerSymm u v edge
  · exact edge
  · exact edge
  · by_cases same : p = q
    · subst q
      have kept : (T p).graph.Adj u v := by simpa [adjacent] using edge
      simpa [adjacent] using kept.symm
    · simp only [adjacent,dite_eq_right same] at edge

theorem adjacent_irrefl : ∀ u, ¬adjacent M T u u := by
  rintro (u | ⟨p,u⟩)
  · exact M.innerIrrefl u
  · simpa [adjacent] using (T p).graph.irrefl (v := u)

def graph : SimpleGraph (Vertex M T) where
  Adj := adjacent M T
  symm := ⟨adjacent_symm M T⟩
  loopless := ⟨adjacent_irrefl M T⟩
instance : DecidableRel (graph M T).Adj := inferInstanceAs (DecidableRel (adjacent M T))
instance : (graph M T).LocallyFinite := fun _ => Subtype.fintype _

def child (p : Port) (v : Fin (T p).size) : Vertex M T := .inr ⟨p,v⟩
def lift (p : Port) : HalfVertex (T p).toRaw → Vertex M T
  | .inl v => child M T p v
  | .inr c => .inl (M.ring p c)

theorem lift_injective (p : Port) : Function.Injective (lift M T p) := by
  rintro (u | c) (v | d) same
  · apply congrArg Sum.inl
    simpa [lift,child,Sigma.mk.inj_iff] using same
  · cases same
  · cases same
  · have h : (p,c) = (p,d) := ring_injective M (Sum.inl.inj same)
    exact congrArg Sum.inr (congrArg Prod.snd h)

def markLift (u : Core M.toRaw) : Mark M.toRaw → Vertex M T
  | .inl b =>
      let pc := location M.toRaw u
      child M T pc.1 (if b then ((T pc.1).boundary false pc.2).2
        else ((T pc.1).boundary false pc.2).1)
  | .inr v => .inl v

theorem markLift_injective (u : Core M.toRaw) : Function.Injective (markLift M T u) := by
  rintro (b | v) (d | w) same
  · have pair := (T (location M.toRaw u).1).boundaryDistinct false (location M.toRaw u).2
    have reversed := pair.symm
    cases b <;> cases d <;> simp_all [markLift,child,Sigma.mk.inj_iff]
  · cases same
  · cases same
  · exact congrArg Sum.inr (Sum.inl.inj same)

theorem mark_at_ring (p : Port) (c : Column) (b : Bool) :
    markLift M T (M.ring p c) (.inl b) =
      child M T p (if b then ((T p).boundary false c).2
        else ((T p).boundary false c).1) := by
  unfold markLift
  rw [location_ring M p c]

def star : Vertex M T → List (Vertex M T)
  | .inl u => (localStar M.toRaw u).map (markLift M T u)
  | .inr ⟨p,v⟩ => ((T p).template false v).map (lift M T p)

theorem star_nodup : ∀ v, (star M T v).Nodup := by
  rintro (u | ⟨p,v⟩)
  · exact (local_nodup M u).map (markLift_injective M T u)
  · exact ((T p).templateNodup false v).map (lift_injective M T p)

theorem cross_ring (p q : Port) (c : Column) (v : Fin (T q).size) :
    (graph M T).Adj (.inl (M.ring p c)) (child M T q v) ↔
      ∃ h : p = q, (T q).attach false v c := by
  constructor
  · rintro ⟨d,equal,attached⟩
    have same : (p,c) = (q,d) := ring_injective M equal
    cases same
    exact ⟨rfl,attached⟩
  · rintro ⟨rfl,attached⟩
    exact ⟨c,rfl,attached⟩

theorem child_adj (p : Port) (u v : Fin (T p).size) :
    (graph M T).Adj (child M T p u) (child M T p v) ↔ (T p).graph.Adj u v := by
  simp [graph,adjacent,child]

theorem core_star_core (u v : Core M.toRaw) :
    .inl v ∈ star M T (.inl u) ↔ v ∈ M.inner u := by
  simp only [star,List.mem_map]
  constructor
  · rintro ⟨b | w,member,same⟩
    · cases same
    · have equal : w = v := Sum.inl.inj same
      rw [← equal]
      exact (local_core M u w).mp member
  · intro member
    exact ⟨.inr v,(local_core M u v).mpr member,rfl⟩

theorem child_star (p : Port) (u : Fin (T p).size) (v : Vertex M T) :
    v ∈ star M T (child M T p u) ↔ (graph M T).Adj (child M T p u) v := by
  rcases v with v | ⟨q,v⟩
  · simp only [star,child,List.mem_map]
    constructor
    · rintro ⟨w | c,member,same⟩
      · cases same
      · exact ⟨c,(Sum.inl.inj same).symm,((T p).templateRow false u c).mp member⟩
    · rintro ⟨c,rfl,attached⟩
      exact ⟨.inr c,((T p).templateRow false u c).mpr attached,rfl⟩
  · by_cases same : p = q
    · subst q
      change (child M T p v ∈ ((T p).template false u).map (lift M T p)) ↔ _
      rw [← show lift M T p (.inl v) = child M T p v from rfl,
        List.mem_map_of_injective (lift_injective M T p)]
      exact ((T p).templateCaps false u v).trans (child_adj M T p u v).symm
    · constructor
      · rintro member
        obtain ⟨w,_,equal⟩ := List.mem_map.mp member
        rcases w with w | c
        · exact (same (congrArg Sigma.fst (Sum.inr.inj equal))).elim
        · cases equal
      · intro edge
        exact (show False from by simpa only [graph,adjacent,child,dite_eq_right same] using edge).elim

theorem core_star_at_ring (p : Port) (c : Column) :
    star M T (.inl (M.ring p c)) =
      [child M T p ((T p).boundary false c).1,
       child M T p ((T p).boundary false c).2] ++
        (M.inner (M.ring p c)).map Sum.inl := by
  simp only [star,localStar,M.ringHole,Option.isSome_some,ite_true,
    List.map_append,List.map_cons,List.map_nil,List.map_map]
  simp only [mark_at_ring,Bool.false_eq_true,ite_false,ite_true]
  congr 1

theorem core_star_interior (u : Core M.toRaw) (h : M.hole u = none) :
    star M T (.inl u) = (M.inner u).map Sum.inl := by
  simp [star,localStar,h,List.map_map,markLift,Function.comp_def]

theorem core_star_cap (u : Core M.toRaw) (p : Port) (v : Fin (T p).size) :
    child M T p v ∈ star M T (.inl u) ↔
      (graph M T).Adj (.inl u) (child M T p v) := by
  cases at_hole : M.hole u with
  | none =>
    have outside : ∀ c : Column, u ≠ M.ring p c := by
      intro c same
      rw [same,M.ringHole] at at_hole
      cases at_hole
    simp [core_star_interior M T u at_hole,List.mem_map,child,graph,adjacent,outside]
  | some pc =>
    rcases pc with ⟨q,c⟩
    have at_ring := M.holeRing u q c at_hole
    subst u
    rw [cross_ring]
    by_cases same : q = p
    · subst p
      simpa [core_star_at_ring,child,List.mem_map,Sigma.mk.inj_iff] using
        (T q).boundaryAdjacent false v c
    · have different : p ≠ q := Ne.symm same
      simp [core_star_at_ring,child,List.mem_map,same,different]

theorem star_adjacent (u v : Vertex M T) :
    v ∈ star M T u ↔ (graph M T).Adj u v := by
  rcases u with u | ⟨p,u⟩
  · rcases v with v | ⟨q,v⟩
    · exact core_star_core M T u v
    · exact core_star_cap M T u q v
  · exact child_star M T p u v

def rows : GraphRotationRows.Rows (graph M T) :=
  ⟨star M T,star_nodup M T,star_adjacent M T⟩

theorem core_next (u : Core M.toRaw) (v : Mark M.toRaw)
    (member : v ∈ localStar M.toRaw u) :
    (rows M T).next (.inl u) (markLift M T u v) =
      markLift M T u (next M.toRaw u v) :=
  ListRotationTransport.next_map (markLift M T u) (markLift_injective M T u)
    (localStar M.toRaw u) (local_nodup M u) v member

theorem child_next (p : Port) (u : Fin (T p).size) (v : HalfVertex (T p).toRaw)
    (member : v ∈ (T p).template false u) :
    (rows M T).next (child M T p u) (lift M T p v) =
      lift M T p (((T p).template false u).formPerm v) :=
  ListRotationTransport.next_map (lift M T p) (lift_injective M T p)
    ((T p).template false u) ((T p).templateNodup false u) v member

end FourColor.PortedSphereAssembly
