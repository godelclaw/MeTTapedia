import MettapediaFourColor.TwoTipOuterDisk
import MettapediaFourColor.RotationStarBypass
import MettapediaFourColor.ConnectedRegionBoundary

/-!
# The independent hats and the full wheel form a connected cluster

The hats occupy alternating positions of the actual twelve-port exterior
disk. Each sees exactly two cluster neighbours in its consecutive rim
sector. Bypassing a hat therefore joins its two retained neighbours by
an actual path, and the six retained ports connect the whole complement.
-/
namespace FourColor.TwoTipIndependentCluster

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap ExceptionalCoreOrientation
open TwoTipHatChordSupply (rim boundary NoFour Rigid)
open TwoTipOuterIncidence (slot kIndex circuit tip extraAt incidentBefore incidentAfter)
open TwoTipOuterDisk (keep retained toAfter toBefore)

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (N : TwoTipFourRecognition.Form G)

local notation "A" => rim N
local notation "P" => circuit N
local notation "T" => TwoTipFourRecognition.triangular N
local notation "K" => keep N

def cluster : Set V := {v | v ∉ K ∨ ∃ a : Fin 12, a.val % 2 = 1 ∧ P a = v}

local notation "U" => cluster N

def Independent : Prop := ∀ i j, Rigid N.k i → Rigid N.k j →
  ¬ G.Adj (boundary N i) (boundary N j)

theorem rigid_slots : ∀ k : Fin 5, ∀ a : Fin 12, a.val % 2 = 1 →
    ∃ i, slot k a = .inl i ∧ Rigid k.val i := by
  unfold Rigid
  decide +kernel

theorem slot_rigid (a : Fin 12) (odd : a.val % 2 = 1) :
    ∃ i, P a = boundary N i ∧ Rigid N.k i := by
  obtain ⟨i,ordinary,rigid⟩ := rigid_slots (kIndex N) a odd
  exact ⟨i,by simp only [circuit,TwoTipOuterIncidence.label,ordinary,Sum.elim_inl],rigid⟩

theorem rim_inside (i : Fin 10) : A i ∈ U :=
  Or.inl (FiveRimOuterReturns.rim_deleted N.rotation N.d i)

theorem hub_inside : N.d.fst ∈ U :=
  Or.inl (FiveRimOuterReturns.hub_deleted N.rotation N.d (n := 5))

theorem hat_inside (a : Fin 12) (odd : a.val % 2 = 1) : P a ∈ U :=
  Or.inr ⟨a,odd,rfl⟩

theorem anchor_outside (noFour : NoFour N) (distinct : extraAt N 0 ≠ extraAt N (tip N))
    (a : Fin 12) (even : a.val % 2 = 0) : P a ∉ U := by
  rintro (removed | ⟨b,odd,same⟩)
  · exact removed (retained N a)
  · have equal := TwoTipOuterIncidence.circuit_injective N noFour distinct same
    rw [equal,even] at odd
    omega

theorem inside_connected : (G.induce U).Connected := by
  let root : U := ⟨N.d.fst,hub_inside N⟩
  have atRim (i : Fin 10) : (G.induce U).Reachable
      root ⟨A i,rim_inside N i⟩ :=
    (show (G.induce U).Adj root ⟨A i,rim_inside N i⟩ from
      WheelNeighborhood.adjacent N.rotation N.d i).reachable
  have atHat (a : Fin 12) (odd : a.val % 2 = 1) :
      (G.induce U).Reachable root ⟨P a,hat_inside N a odd⟩ :=
    (atRim (incidentAfter N a)).trans (show (G.induce U).Adj
      ⟨A (incidentAfter N a),rim_inside N _⟩ ⟨P a,hat_inside N a odd⟩ from
        (TwoTipOuterIncidence.corner N a).1).reachable
  have reaches (v : U) : (G.induce U).Reachable root v := by
    obtain ⟨v,inside⟩ := v
    rcases inside with removed | ⟨a,odd,rfl⟩
    · by_cases hub : v = N.d.fst
      · subst v
        exact .refl _
      · have atRimIndex : ∃ i, A i = v := by
          by_contra absent
          exact removed ((FiveRimOuterReturns.mem_keep N.rotation N.d (n := 5) v).mpr
            ⟨hub,by simpa only [not_exists] using fun i equal => absent ⟨i,equal.symm⟩⟩)
        obtain ⟨i,rfl⟩ := atRimIndex
        exact atRim i
    · exact atHat a odd
  exact { nonempty := ⟨root⟩, preconnected := fun u v => (reaches u).symm.trans (reaches v) }

variable (noFour : NoFour N) (distinct : extraAt N 0 ≠ extraAt N (tip N))
  (independent : Independent N)

include noFour distinct independent in
theorem hat_neighbours (a : Fin 12) (odd : a.val % 2 = 1) (w : V)
    (edge : G.Adj (P a) w) :
    w ∈ U ↔ w = A (incidentBefore N a) ∨ w = A (incidentAfter N a) := by
  constructor
  · rintro (old | ⟨b,otherOdd,rfl⟩)
    · have member : w ∈ G.neighborFinset (P a) \ K :=
        Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr edge,old⟩
      rw [TwoTipOuterDisk.lost N noFour distinct a] at member
      simpa only [Finset.mem_insert,Finset.mem_singleton] using member
    · obtain ⟨i,atA,rigidI⟩ := slot_rigid N a odd
      obtain ⟨j,atB,rigidJ⟩ := slot_rigid N b otherOdd
      rw [atA,atB] at edge
      exact (independent i j rigidI rigidJ edge).elim
  · rintro (same | same) <;> rw [same] <;> exact rim_inside N _

include noFour distinct independent in
theorem bypass (a : Fin 12) (odd : a.val % 2 = 1) (u v : ↥(Uᶜ))
    (first : G.Adj (P a) u.val) (second : G.Adj (P a) v.val) :
    (G.induce Uᶜ).Reachable u v := by
  obtain ⟨i,slotAt,rigid⟩ := rigid_slots (kIndex N) a odd
  have turn := TwoTipOuterDisk.middle_turn N a
  have distinctContacts : (toAfter N a).snd ≠ (toBefore N a).snd := by
    change A (incidentAfter N a) ≠ A (incidentBefore N a)
    simp only [incidentAfter,incidentBefore,slotAt,Sum.elim_inl,id_eq]
    intro same
    exact (by decide +kernel : ∀ i : Fin 10, i + 1 ≠ i) i
      (TwoTipHatChordSupply.rim_injective N same)
  have middle : N.rotation.vertexRotation (toAfter N a) = toBefore N a :=
    turn.resolve_left (fun same => distinctContacts (congrArg (fun d : G.Dart => d.snd) same))
  have corner : Corner N.rotation (P a) (A (incidentAfter N a)) (A (incidentBefore N a)) :=
    ⟨(toAfter N a).adj,(toBefore N a).adj,middle⟩
  exact RotationStarBypass.two N.rotation T N.sphere.cyclic U (toBefore N a)
    (A (incidentAfter N a)) corner (hat_neighbours N noFour distinct independent a odd)
    u v first second

def evenIndex (i : Fin 6) : Fin 12 := ⟨2 * i.val,by have := i.isLt; omega⟩

def oddIndex (i : Fin 6) : Fin 12 := ⟨2 * i.val + 1,by have := i.isLt; omega⟩

theorem even_range (a : Fin 12) (even : a.val % 2 = 0) : ∃ i, evenIndex i = a := by
  refine ⟨⟨a.val / 2,by have := a.isLt; omega⟩,Fin.ext ?_⟩
  simp only [evenIndex,Fin.val_mk]
  omega

theorem odd_range (a : Fin 12) (odd : a.val % 2 = 1) : ∃ i, oddIndex i = a := by
  refine ⟨⟨a.val / 2,by have := a.isLt; omega⟩,Fin.ext ?_⟩
  simp only [oddIndex,Fin.val_mk]
  omega

theorem odd_successor : ∀ a : Fin 12, a.val % 2 = 0 → (a + 1).val % 2 = 1 := by
  decide +kernel

theorem odd_predecessor : ∀ a : Fin 12, a.val % 2 = 0 → (a - 1).val % 2 = 1 := by
  decide +kernel

theorem even_of_outside (a : Fin 12) (live : P a ∉ U) : a.val % 2 = 0 := by
  by_contra! odd
  exact live (hat_inside N a (by omega))

private def contacts_at (k : Fin 5) (a : Fin 12) (i : Fin 10) : Prop :=
  match slot k a with
  | .inl j => i = j ∨ i = j + 1
  | .inr false => i = 0
  | .inr true => i.val = 2 * k.val + 1

private instance (k : Fin 5) (a : Fin 12) (i : Fin 10) : Decidable (contacts_at k a i) := by
  unfold contacts_at
  rcases slot k a with j | b
  · infer_instance
  · cases b <;> infer_instance

private theorem disjoint_contacts : ∀ k : Fin 5, ∀ a b : Fin 12, ∀ i : Fin 10,
    a.val % 2 = 0 → b.val % 2 = 0 → contacts_at k a i → contacts_at k b i → a = b := by
  decide +kernel

private theorem at_contact (a : Fin 12) (i : Fin 10)
    (read : i = incidentBefore N a ∨ i = incidentAfter N a) : contacts_at (kIndex N) a i := by
  unfold contacts_at
  rcases h : slot (kIndex N) a with j | b
  · simpa only [incidentBefore,incidentAfter,h,Sum.elim_inl,id_eq] using read
  · cases b
    · simpa only [incidentBefore,incidentAfter,h,Sum.elim_inr,Bool.false_eq_true,
        ite_false,or_self] using read
    · simp only [incidentBefore,incidentAfter,h,Sum.elim_inr,ite_true,or_self] at read
      exact congrArg Fin.val read

include noFour distinct in
theorem frontier_port (v : V) (live : v ∉ U) (i : Fin 10) (adj : G.Adj (A i) v) :
    ∃ a, P a = v ∧ a.val % 2 = 0 ∧ contacts_at (kIndex N) a i := by
  have kept : v ∈ K := by
    by_contra absent
    exact live (Or.inl absent)
  obtain ⟨a,rfl⟩ := TwoTipOuterDisk.frontier N v kept _
    (FiveRimOuterReturns.rim_deleted N.rotation N.d i) adj.symm
  exact ⟨a,rfl,even_of_outside N a live,at_contact N a i
    ((TwoTipOuterDisk.contacts N noFour distinct a i).mp adj.symm)⟩

include noFour distinct in
theorem one_rim_neighbour (i : Fin 10) (u v : V) (keepU : u ∉ U) (keepV : v ∉ U)
    (first : G.Adj (A i) u) (second : G.Adj (A i) v) : u = v := by
  obtain ⟨a,rfl,evenA,readA⟩ := frontier_port N noFour distinct u keepU i first
  obtain ⟨b,rfl,evenB,readB⟩ := frontier_port N noFour distinct v keepV i second
  exact congrArg P (disjoint_contacts (kIndex N) a b i evenA evenB readA readB)

def anchor (i : Fin 6) : ↥(Uᶜ) :=
  ⟨P (evenIndex i),anchor_outside N noFour distinct _ (by simp [evenIndex])⟩

include independent in
theorem advance (i : Fin 6) : (G.induce Uᶜ).Reachable
    (anchor N noFour distinct i) (anchor N noFour distinct (i + 1)) := by
  let a := evenIndex i + 1
  have odd : a.val % 2 = 1 :=
    (by decide +kernel : ∀ i : Fin 6, (evenIndex i + 1).val % 2 = 1) i
  have forward : a + 1 = evenIndex (i + 1) :=
    (by decide +kernel : ∀ i : Fin 6, (evenIndex i + 1) + 1 = evenIndex (i + 1)) i
  apply bypass N noFour distinct independent a odd
  · exact (TwoTipOuterIncidence.circuit_edges N (evenIndex i)).symm
  · change G.Adj (P a) (P (evenIndex (i + 1)))
    rw [← forward]
    exact TwoTipOuterIncidence.circuit_edges N a

include independent in
theorem anchors_connected (i : Fin 6) : (G.induce Uᶜ).Reachable
    (anchor N noFour distinct 0) (anchor N noFour distinct i) := by
  have step (j : Fin 6) := advance N noFour distinct independent j
  fin_cases i
  · exact .refl _
  · exact step 0
  · exact (step 0).trans (step 1)
  · exact ((step 0).trans (step 1)).trans (step 2)
  · exact (((step 0).trans (step 1)).trans (step 2)).trans (step 3)
  · exact ((((step 0).trans (step 1)).trans (step 2)).trans (step 3)).trans (step 4)

include noFour distinct independent in
theorem outside_connected : (G.induce Uᶜ).Connected := by
  let root := anchor N noFour distinct 0
  apply ConnectedRegionBoundary.connected G Uᶜ root N.sphere.connected
  have anchorPath (a : Fin 12) (u : ↥(Uᶜ)) (read : P a = u.val) :
      (G.induce Uᶜ).Reachable u root := by
    have even := even_of_outside N a (read ▸ u.property)
    obtain ⟨i,value⟩ := even_range a even
    have equal : anchor N noFour distinct i = u := Subtype.ext ((congrArg P value).trans read)
    rw [← equal]
    exact (anchors_connected N noFour distinct independent i).symm
  intro v outside u edge
  have inside : v ∈ U := by simpa only [Set.mem_compl_iff,not_not] using outside
  rcases inside with removed | ⟨a,odd,rfl⟩
  · have kept : u.val ∈ K := by
      by_contra absent
      exact u.property (Or.inl absent)
    obtain ⟨a,read⟩ := TwoTipOuterDisk.frontier N u.val kept v removed edge.symm
    exact anchorPath a u read
  · have even : (a + 1).val % 2 = 0 :=
      (by decide +kernel : ∀ a : Fin 12, a.val % 2 = 1 → (a + 1).val % 2 = 0) a odd
    let port : ↥(Uᶜ) := ⟨P (a + 1),anchor_outside N noFour distinct _ even⟩
    exact (bypass N noFour distinct independent a odd u port edge
      (TwoTipOuterIncidence.circuit_edges N a)).trans (anchorPath (a + 1) port rfl)

include noFour distinct in
theorem crosses : ∃ v ∈ U, ∃ w ∉ U, G.Adj v w :=
  ⟨A (incidentAfter N 0),rim_inside N _,P 0,anchor_outside N noFour distinct 0 (by decide),
    (TwoTipOuterIncidence.corner N 0).1⟩

end
end FourColor.TwoTipIndependentCluster
