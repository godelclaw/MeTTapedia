import MettapediaFourColor.RotationStarArc
import MettapediaFourColor.WheelGeometricDomain

/-!
# Deleting vertices with a connected remaining link

On a triangulated sphere, delete a centre, any selection of its
neighbours, then an independent set in the second layer. Each deletion
permits paths through that vertex to detour around a single arc of
its link. The statement makes no assumptions on the colouring.
-/
namespace FourColor.Augment.Local.Port.Wheel
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap RotationStarArc
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type*} {G : SimpleGraph V} {A : Set V} {x y : V}

/-- A detour can be made from one fixed neighbour to each of the others. -/
def Detour (G : SimpleGraph V) (A : Set V) (x : V) :=
  ∃ r : ((insert x A : Set V)ᶜ : Set V), ∀ v : ((insert x A : Set V)ᶜ : Set V),
    G.Adj x v.val → (G.induce (insert x A : Set V)ᶜ).Reachable r v

theorem detour_connected (conn : (G.induce Aᶜ).Connected) (h : Detour G A x) :
    (G.induce (insert x A : Set V)ᶜ).Connected := by
  obtain ⟨r,reach⟩ := h
  let B := (insert x A : Set V)ᶜ
  let f (z : (Aᶜ : Set V)) : B := if e : z.val = x then r else ⟨z.val,not_or.mpr ⟨e,z.property⟩⟩
  have keep (v : B) : f ⟨v.val,(not_or.mp v.property).2⟩ = v :=
    dite_eq_right (not_or.mp v.property).1
  have step {u v : (Aᶜ : Set V)} (e : (G.induce Aᶜ).Adj u v) :
      (G.induce B).Reachable (f u) (f v) := by
    change G.Adj u.val v.val at e
    unfold f
    split <;> split
    · exact .refl _
    · apply reach
      change G.Adj x v.val
      subst x
      exact e
    · apply Reachable.symm
      apply reach
      change G.Adj x u.val
      exact (by subst x; exact e.symm)
    apply Adj.reachable
    exact e
  have path {u v : (Aᶜ : Set V)} (p : (G.induce Aᶜ).Walk u v) :
      (G.induce B).Reachable (f u) (f v) := by
    induction p with
    | nil => exact .refl _
    | cons e _ ih => exact (step e).trans ih
  let : Nonempty B := ⟨r⟩
  refine ⟨fun u v => ?_⟩
  obtain ⟨p⟩ := conn.preconnected ⟨u.val,(not_or.mp u.property).2⟩
    ⟨v.val,(not_or.mp v.property).2⟩
  simpa only [keep] using path p

variable [Finite V] [G.LocallyFinite] {R : Data G} (geo : WheelGeometricDomain.Data R)

include geo in
theorem detour (e : G.Adj x y)
    (cut : A = ∅ ∨ y ∈ A)
    (small : ∀ v ∈ A, G.Adj x v → v = y ∨ G.Adj y v) : Detour G A x := by
  let n := G.degree x
  have room : 5 ≤ n := geo.minimum_degree x
  let d : G.Dart := ⟨(x,y),e⟩
  let z := point R d
  let B := (insert x A : Set V)ᶜ
  have usable (i : ℕ) (lo : 2 ≤ i) (hi : i+1 < n) : z i ∈ B := by
    have link : G.Adj x (z i) := (corner R d i).1
    refine not_or.mpr ⟨link.ne.symm,fun gone => ?_⟩
    let zero : Fin n := ⟨0,by omega⟩
    let j : Fin n := ⟨i,by omega⟩
    have init : WheelNeighborhood.neighbor R d zero = y := by
      change (WheelNeighborhood.around R d 0).snd = y
      simp only [WheelNeighborhood.around,pow_zero,Equiv.Perm.one_apply]
      rfl
    rcases small _ gone link with same|edge
    · have h := WheelNeighborhood.neighbor_injective R d geo.cyclic (n := n) rfl
        (by omega) (a₁ := j) (a₂ := zero) (same.trans init.symm)
      exact (by have t : i = 0 := congrArg Fin.val h; omega)
    rw [← init] at edge
    have h := (WheelNeighborhood.rim_adj_iff R d geo.triangular geo.cyclic (n := n)
      rfl (by omega) geo.triangle_facial zero j).mp edge
    rcases h with t|t
    · have v : i = (0 + 1) % n := congrArg Fin.val t
      rw [Nat.mod_eq_of_lt (by omega)] at v
      omega
    have v : 0 = (i + 1) % n := congrArg Fin.val t
    rw [Nat.mod_eq_of_lt hi] at v
    omega
  refine ⟨⟨z 2,usable 2 le_rfl (by omega)⟩,?_⟩
  rintro ⟨v,hv⟩ link
  obtain ⟨i,eq⟩ := WheelNeighborhood.covers R d geo.cyclic (n := n) rfl link
  have last : z i.val ∈ B := (show z i.val = v from eq).symm ▸ hv
  have walk : ∀ j, min 2 i.val ≤ j → j ≤ max 2 i.val → z j ∈ B := by
    intro j l r
    by_cases same : j = i.val
    · rwa [same]
    by_cases low : j < 2
    · have a : i.val = 0 := by omega
      have zero : z i.val = y := by
        rw [a]
        change (WheelNeighborhood.around R d 0).snd = y
        simp only [WheelNeighborhood.around,pow_zero,Equiv.Perm.one_apply]
        rfl
      have empty := cut.resolve_right fun m => (not_or.mp last).2 (zero.symm ▸ m)
      exact not_or.mpr ⟨(corner R d j).1.ne.symm,by rw [empty]; simp⟩
    exact usable j (by omega) (by omega)
  have f := reachable R geo.triangular d B (min 2 i.val) (max 2 i.val) (by omega) walk
  change z i.val = v at eq
  subst v
  rcases le_total 2 i.val with h|h
  · simpa only [min_eq_left h,max_eq_right h] using f
  simpa only [min_eq_right h,max_eq_left h] using f.symm


include geo in
/-- Each new vertex has a neighbour in the old patch which sees
all its other neighbours in the enlarged patch. Order is immaterial. -/
theorem peel (conn : (G.induce Aᶜ).Connected) (T : Set V)
    (link : ∀ v ∈ T, ∃ u ∈ A, G.Adj v u ∧
      ∀ w ∈ A ∪ T, G.Adj v w → w = u ∨ G.Adj u w) :
    (G.induce (A ∪ T)ᶜ).Connected := by
  suffices ∀ U : Set V, U ⊆ T → (G.induce (A ∪ U)ᶜ).Connected from this T Set.Subset.rfl
  intro U
  induction U, Set.toFinite U using Set.Finite.induction_on with
  | empty => intro _; rw [Set.union_empty]; exact conn
  | @insert v U _ _ ih =>
    intro sub
    have old := ih ((Set.subset_insert v U).trans sub)
    obtain ⟨u,hu,vu,step⟩ := link v (sub (Set.mem_insert _ _))
    rw [Set.union_insert]
    exact detour_connected old (detour geo vu (.inr (.inl hu))
      fun w hw => step w (Set.union_subset_union_right _ ((Set.subset_insert v U).trans sub) hw))

def core (G : SimpleGraph V) (x : V) := {v | v = x ∨ G.Adj x v}

structure Layer (G : SimpleGraph V) (x : V) (S : Set V) : Prop where
  far : ∀ v ∈ S, v ∉ core G x
  joined : ∀ v ∈ S, ∃ w, G.Adj x w ∧ G.Adj w v
  independent : ∀ v ∈ S, ∀ w ∈ S, ¬ G.Adj v w

include geo in
theorem outside_core (con : G.Connected) (x : V) : (G.induce (core G x)ᶜ).Connected := by
  obtain ⟨w,e⟩ := (G.degree_pos_iff_exists_adj x).mp
    (lt_of_lt_of_le (by decide : 0 < 5) (geo.minimum_degree x))
  have start : (G.induce (∅ : Set V)ᶜ).Connected := by
    rw [Set.compl_empty]
    exact (SimpleGraph.induceUnivIso G).connected_iff.mpr con
  have first := detour_connected start (detour geo e (.inl rfl) (by simp))
  rw [show core G x = insert x (∅ : Set V) ∪ G.neighborSet x by
    ext z
    simp [core]]
  apply peel geo first
  intro v hv
  refine ⟨x,.inl rfl,(show G.Adj x v from hv).symm,?_⟩
  rintro w ((h|h)|h) _
  · exact .inl h
  · exact False.elim h
  exact .inr h

include geo in
theorem Layer.outside {S : Set V} (s : Layer G x S) (con : G.Connected) :
    (G.induce (core G x ∪ S)ᶜ).Connected := by
  apply peel geo (outside_core geo con x)
  intro v hv
  obtain ⟨y,xy,yv⟩ := s.joined v hv
  refine ⟨y,.inr xy,yv.symm,?_⟩
  rintro w ((rfl|xw)|hw) vw
  · exact (s.far v hv (.inr vw.symm)).elim
  · by_cases eq : w = y
    · exact .inl eq
    exact .inr ((geo.four_cycle_chord x y v w xy yv vw xw.symm
      (fun e => s.far v hv (.inl e.symm)) (Ne.symm eq)).resolve_left
        (fun h => s.far v hv (.inr h)))
  exact (s.independent v hv w hw vw).elim

omit [Finite V] [G.LocallyFinite] in
theorem Layer.inside {S : Set V} (s : Layer G x S) : (G.induce (core G x ∪ S)).Connected := by
  let K := core G x ∪ S
  let c : K := ⟨x,.inl (.inl rfl)⟩
  have radial {v} (h : G.Adj x v) :
      (G.induce K).Reachable c ⟨v,.inl (.inr h)⟩ := Adj.reachable h
  have fromCentre (v : K) : (G.induce K).Reachable c v := by
    obtain ⟨v,(rfl|h)|h⟩ := v
    · exact .refl _
    · exact radial h
    obtain ⟨u,e,g⟩ := s.joined v h
    exact (radial e).trans (Adj.reachable g)
  let : Nonempty K := ⟨c⟩
  exact ⟨fun v w => (fromCentre v).symm.trans (fromCentre w)⟩

end
end FourColor.Augment.Local.Port.Wheel
