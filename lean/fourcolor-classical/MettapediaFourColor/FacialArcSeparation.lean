import MettapediaFourColor.FacialStarSeparation

/-!
# Alternating paths across an arbitrary facial star

The two return edges of a path cut the cyclic star of their common centre
into two arcs. Face potentials are constant along either arc and change
across a return edge. Consequently vertex-disjoint paths avoiding the
centre cannot have alternating endpoints in that star. No degree or path
length bound is imposed.
-/

namespace FourColor.FacialArcSeparation

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24WalkFaceParityCut GoertzelV24WalkCycleParity
open GoertzelV24OrbitFaceParityBoundary GoertzelV24PrimalCycleSpace
open SimpleGraphDartRotation

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

noncomputable section

private theorem add_zero_iff (a b : F2) : a + b = 0 ↔ a = b := by
  constructor
  · intro zero
    calc
      a = a + 0 := by simp
      _ = a + (b + b) := by rw [zmod2_add_self]
      _ = (a + b) + b := by rw [add_assoc]
      _ = b := by rw [zero]; simp
  · rintro rfl
    exact zmod2_add_self _

private theorem interval_constant {A : Type*} (f : ℕ → A) {a b : ℕ}
    (ab : a ≤ b) (step : ∀ k, a ≤ k → k < b → f k = f (k + 1)) :
    f a = f b := by
  have reaches : ∀ k, a ≤ k → k ≤ b → f a = f k := by
    intro k ak
    induction k, ak using Nat.le_induction with
    | base => intro _; rfl
    | succ k ak ih =>
        intro kb
        exact (ih (by omega)).trans (step k ak (by omega))
  exact reaches b ab le_rfl

variable (data : Data G)
  (rotation : VertexRotationCyclic data.toRotationSystem)
  (dual : (interiorDualGraph (orbitFaceBoundary data.toRotationSystem)
    (Finset.univ : Finset (OrbitFace data.toRotationSystem))).Connected)
  (connected : G.Connected)
  (euler : (Fintype.card V : Int) - Fintype.card G.edgeSet +
    Fintype.card (OrbitFace data.toRotationSystem) = 2)

include rotation dual connected euler in
/-- The ordered ports may have arbitrary width. Consecutive inward darts
turn to consecutive outward darts at the actual centre. Alternating paths
outside that centre cannot be vertex-disjoint. -/
theorem no_crossing {n : ℕ} {z : V} (port : Fin n → V)
    (injective : Function.Injective port) (edge : ∀ i, G.Adj z (port i))
    (turn : ∀ i j : Fin n, i.val + 1 = j.val →
      data.toRotationSystem.phi ⟨(port i,z),(edge i).symm⟩ =
        ⟨(z,port j),edge j⟩)
    (u x v y : Fin n) (ux : u < x) (xv : x < v) (vy : v < y)
    (p : G.Walk (port u) (port v)) (outsideP : z ∉ p.support)
    (q : G.Walk (port x) (port y)) (outsideQ : z ∉ q.support)
    (disjoint : ∀ w ∈ q.support, w ∉ p.support) : False := by
  have uv : u ≠ v := ne_of_lt (lt_trans ux xv)
  let r : G.Walk (port u) (port v) := .cons (edge u).symm (.cons (edge v) .nil)
  let closed := r.append p.reverse
  obtain ⟨labels,potential⟩ := exists_orbitFaceLabeling_eq_walkEdgeParity
    data dual connected euler closed
  have absent (i : Fin n) : s(z,port i) ∉ p.edges := fun h =>
    outsideP (p.fst_mem_support_of_mem_edges h)
  have left_same (i : Fin n) : s(z,port i) = s(port u,z) ↔ i = u := by
    constructor
    · intro same
      rcases Sym2.eq_iff.mp same with h | h
      · exact False.elim ((edge u).ne h.1)
      · exact injective h.2
    · rintro rfl
      exact Sym2.eq_swap
  have right_same (i : Fin n) : s(z,port i) = s(z,port v) ↔ i = v := by
    constructor
    · intro same
      rcases Sym2.eq_iff.mp same with h | h
      · exact injective h.2
      · exact False.elim ((edge v).ne h.1)
    · rintro rfl
      rfl
  have parity (i : Fin n) : walkEdgeParity closed
      (data.toRotationSystem.edgeOf ⟨(z,port i),edge i⟩) =
        if i = u ∨ i = v then 1 else 0 := by
    change (↑(List.count s(z,port i)
      ([s(port u,z),s(z,port v)] ++ p.reverse.edges)) : F2) = _
    rw [List.count_append, Walk.edges_reverse, List.count_reverse,
      List.count_eq_zero.mpr (absent i), Nat.add_zero]
    have left_rev : s(port u,z) = s(z,port i) ↔ i = u := eq_comm.trans (left_same i)
    have right_rev : s(z,port v) = s(z,port i) ↔ i = v := eq_comm.trans (right_same i)
    simp only [List.count_cons, List.count_nil, beq_iff_eq,
      left_rev, right_rev]
    by_cases iu : i = u
    · simp [iu,uv]
    · by_cases iv : i = v
      · simp [iv,Ne.symm uv]
      · simp [iu,iv]
  let sector (k : ℕ) : F2 := if h : k < n then
    labels (dartOrbitFace data.toRotationSystem
      ⟨(port ⟨k,h⟩,z),(edge ⟨k,h⟩).symm⟩) else 0
  have sector_read (i : Fin n) : sector i.val = labels
      (dartOrbitFace data.toRotationSystem ⟨(port i,z),(edge i).symm⟩) := by
    simp [sector]
  have step (k : ℕ) (kn : k + 1 < n) : sector k + sector (k + 1) =
      if k + 1 = u.val ∨ k + 1 = v.val then 1 else 0 := by
    let i : Fin n := ⟨k,by omega⟩
    let j : Fin n := ⟨k+1,kn⟩
    have crossing := congrFun potential (data.toRotationSystem.edgeOf ⟨(z,port j),edge j⟩)
    rw [orbitFaceParityBoundaryLinearMap_apply_edgeOf data.toRotationSystem labels
      ⟨(z,port j),edge j⟩, parity j] at crossing
    change labels (dartOrbitFace data.toRotationSystem ⟨(z,port j),edge j⟩) +
      labels (dartOrbitFace data.toRotationSystem ⟨(port j,z),(edge j).symm⟩) = _ at crossing
    have face := dartOrbitFace_phi_eq data.toRotationSystem
      (⟨(port i,z),(edge i).symm⟩ : G.Dart)
    rw [turn i j rfl] at face
    rw [face] at crossing
    simpa only [← sector_read i, ← sector_read j, Fin.ext_iff, i, j] using crossing
  have natural_order : u.val < x.val ∧ x.val < v.val ∧ v.val < y.val := ⟨ux,xv,vy⟩
  have firstArc : sector x.val = sector (v.val - 1) := by
    apply interval_constant sector (by omega)
    intro k xk kv
    apply (add_zero_iff _ _).mp
    rw [step k (by omega)]
    split_ifs with h
    · omega
    · rfl
  have secondArc : sector v.val = sector y.val := by
    apply interval_constant sector (by omega)
    intro k vk ky
    apply (add_zero_iff _ _).mp
    rw [step k (by omega)]
    split_ifs with h
    · omega
    · rfl
  have crossing : sector (v.val - 1) + sector v.val = 1 := by
    have h := step (v.val - 1) (by omega)
    simpa [show v.val - 1 + 1 = v.val by omega] using h
  have different : sector x.val ≠ sector y.val := by
    apply (f2_add_eq_one_iff_ne _ _).mp
    rw [firstArc, ← secondArc]
    exact crossing
  have avoid : ∀ w ∈ q.support, w ∉ closed.support := by
    intro w hw hc
    rw [Walk.mem_support_append_iff,Walk.support_reverse,List.mem_reverse] at hc
    rcases hc with hc | hc
    · change w ∈ [port u,z,port v] at hc
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl | rfl | rfl
      · exact disjoint _ hw p.start_mem_support
      · exact outsideQ hw
      · exact disjoint _ hw p.end_mem_support
    · exact disjoint _ hw hc
  have same := PrimalPathSeparation.labels_eq_of_disjoint_walk data rotation closed q
    avoid labels potential ⟨(port x,z),(edge x).symm⟩
      ⟨(port y,z),(edge y).symm⟩ rfl rfl
  exact different ((sector_read x).trans (same.trans (sector_read y).symm))

end
end FourColor.FacialArcSeparation
