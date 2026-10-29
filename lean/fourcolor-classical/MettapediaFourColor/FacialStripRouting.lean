import MettapediaFourColor.FacialHoleRouting
import MettapediaFourColor.FacialStarCompletion
import Mathlib.Data.Fintype.EquivFin

/-!
# Routing supplied by an actual facial triangle strip

A complete cyclic star is recovered from one directed edge and the actual
degree. A strip is built by attaching a fresh vertex across its current
frontier edge and choosing either new edge as the next frontier. Every
attachment is an actual facial corner; its degree is five or six.

This geometric construction supplies the facial peeling before any
colouring is read. No table of stars or colouring answers is required.
Routing to the initial edge and finishing a colouring remain distinct.
-/

namespace FourColor.FacialStripRouting

open Color SimpleGraph FacialHoleExchange FacialHoleRouting
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  (data : Data G) (cyclic : data.IsVertexwiseCyclic)

private def orbitNeighbor {n : ℕ} [NeZero n] (d : G.Dart) (i : Fin n) :
    G.neighborSet d.fst :=
  ⟨((data.vertexRotation ^ i.val) d).snd, by
    have edge := ((data.vertexRotation ^ i.val) d).adj
    rwa [FacialStarCompletion.pow_fst] at edge⟩

include cyclic in
omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem orbit_surjective {n : ℕ} [NeZero n] (d : G.Dart)
    (degree : G.degree d.fst = n) : Function.Surjective (orbitNeighbor data d : Fin n → _) := by
  intro v
  obtain ⟨k,bound,same⟩ := FacialStarCompletion.covers data cyclic d
    (⟨(d.fst,v),v.property⟩ : G.Dart) rfl
  refine ⟨⟨k,degree ▸ bound⟩,Subtype.ext ?_⟩
  exact congrArg (fun e : G.Dart => e.snd) same

include cyclic in
omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem orbit_injective {n : ℕ} [NeZero n] (d : G.Dart)
    (degree : G.degree d.fst = n) : Function.Injective (orbitNeighbor data d : Fin n → _) := by
  classical
  have size : Fintype.card (Fin n) = Fintype.card (G.neighborSet d.fst) := by
    rw [Fintype.card_fin,G.card_neighborSet_eq_degree,degree]
  exact (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq size)).mpr
    (orbit_surjective data cyclic d degree)

/-- Rotation and degree supply every port, its distinctness and coverage. -/
noncomputable def star {n : ℕ} [NeZero n] (d : G.Dart)
    (degree : G.degree d.fst = n) : Star data n where
  centre := d.fst
  port i := ⟨(orbitNeighbor data d i).val,(orbitNeighbor data d i).property.ne.symm⟩
  injective := by
    intro i j same
    apply orbit_injective data cyclic d degree
    apply Subtype.ext
    exact congrArg (fun x : {v : V // v ≠ d.fst} => x.val) same
  edge i := (orbitNeighbor data d i).property
  cover v edge := by
    obtain ⟨i,same⟩ := orbit_surjective data cyclic d degree ⟨v,edge⟩
    exact ⟨i,congrArg Subtype.val same⟩
  turn i := by
    have around (j : Fin n) :
        (⟨(d.fst,(orbitNeighbor data d j).val),(orbitNeighbor data d j).property⟩ : G.Dart) =
          (data.vertexRotation ^ j.val) d := by
      apply Dart.ext
      exact Prod.ext (FacialStarCompletion.pow_fst data d j.val).symm rfl
    change data.vertexRotation
      (⟨(d.fst,(orbitNeighbor data d i).val),(orbitNeighbor data d i).property⟩ : G.Dart) =
        ⟨(d.fst,(orbitNeighbor data d (i+1)).val),(orbitNeighbor data d (i+1)).property⟩
    rw [around,around]
    by_cases small : i.val+1 < n
    · have value : (i+1).val = i.val+1 := by
        simp only [Fin.val_add,Fin.val_one',Nat.add_mod_mod]
        exact Nat.mod_eq_of_lt small
      rw [value,pow_succ',Equiv.Perm.mul_apply]
    · have last : i.val+1 = n := by omega
      have zero : (i+1).val = 0 := by
        simp only [Fin.val_add,Fin.val_one',Nat.add_mod_mod,last,Nat.mod_self]
      rw [zero,pow_zero,Equiv.Perm.one_apply,← Equiv.Perm.mul_apply,← pow_succ',last]
      have period := FacialStarCompletion.pow_degree data cyclic d
      rwa [degree] at period

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem star_zero {n : ℕ} [NeZero n] (d : G.Dart) (degree : G.degree d.fst = n) :
    ((star data cyclic d degree).port 0).val = d.snd := rfl

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem star_one {n : ℕ} [NeZero n] (d : G.Dart) (degree : G.degree d.fst = n)
    (large : 1 < n) (b : V) (corner : Corner data d.fst d.snd b) :
    ((star data cyclic d degree).port 1).val = b := by
  change ((data.vertexRotation ^ ((1 : Fin n).val)) d).snd = b
  have one : (1 : Fin n).val = 1 := Nat.mod_eq_of_lt large
  rw [one,pow_one]
  obtain ⟨_,_,same⟩ := corner
  exact congrArg (fun e : G.Dart => e.snd) same

/-- Fresh facial triangles construct one induced core. Either of the two
new edges may be the next frontier; all choices precede any colouring. -/
inductive Chain (data : Data G) (a b : V) : Finset V → V → V → ℕ → Type
  | base (edge : G.Adj a b) : Chain data a b {a,b} a b 0
  | attach {region : Finset V} {u v : V} {steps : ℕ}
      (prior : Chain data a b region u v steps) (w : V) (fresh : w ∉ region)
      (face : Corner data w u v ∨ Corner data w v u)
      (degree : G.degree w = 5 ∨ G.degree w = 6)
      (new_edges : ∀ x ∈ region, G.Adj w x ↔ x = u ∨ x = v)
      (left : Bool) :
      Chain data a b (insert w region) (if left then u else w)
        (if left then w else v) (steps+1)

namespace Chain

variable {data : Data G} {a b u v : V} {region : Finset V} {steps : ℕ}

omit [DecidableRel G.Adj] in
theorem frontier (p : Chain data a b region u v steps) :
    u ∈ region ∧ v ∈ region ∧ G.Adj u v := by
  induction p with
  | base edge => exact ⟨by simp,by simp,edge⟩
  | @attach region u v steps prior w fresh face degree new_edges left ih =>
      have wu : G.Adj w u := by
        rcases face with ⟨h,_,_⟩ | ⟨_,h,_⟩ <;> exact h
      have wv : G.Adj w v := by
        rcases face with ⟨_,h,_⟩ | ⟨h,_,_⟩ <;> exact h
      cases left with
      | false => exact ⟨Finset.mem_insert_self _ _,Finset.mem_insert_of_mem ih.2.1,wv⟩
      | true => exact ⟨Finset.mem_insert_of_mem ih.1,Finset.mem_insert_self _ _,wu.symm⟩

omit [DecidableRel G.Adj] in
theorem base_edge (p : Chain data a b region u v steps) : G.Adj a b := by
  induction p with
  | base edge => exact edge
  | attach _ _ _ _ _ _ _ ih => exact ih

omit [DecidableRel G.Adj] in
/-- Actual degrees and corners recover every complete cyclic star and
therefore supply the routing geometry for an arbitrary construction. -/
theorem peeling (p : Chain data a b region u v steps)
    (cyclic : data.IsVertexwiseCyclic) :
    Nonempty (Peeling data {a,b} region steps) := by
  induction p with
  | base => exact ⟨.base⟩
  | @attach region u v steps prior w fresh face degree new_edges left ih =>
      obtain ⟨old⟩ := ih
      obtain ⟨parentU,parentV,_⟩ := prior.frontier
      rcases face with corner | corner
      · have edge := corner.choose
        let d : G.Dart := ⟨(w,u),edge⟩
        rcases degree with five | six
        · let s := star data cyclic d five
          refine ⟨.five old s fresh ?_⟩
          simpa only [s,star_zero] using parentU
        · let s := star data cyclic d six
          refine ⟨.six old s fresh ?_ ?_⟩
          · simpa only [s,star_zero] using parentU
          · simpa only [s,star_one data cyclic d six (by decide +kernel) v corner] using parentV
      · have edge := corner.choose
        let d : G.Dart := ⟨(w,v),edge⟩
        rcases degree with five | six
        · let s := star data cyclic d five
          refine ⟨.five old s fresh ?_⟩
          simpa only [s,star_zero] using parentV
        · let s := star data cyclic d six
          refine ⟨.six old s fresh ?_ ?_⟩
          · simpa only [s,star_zero] using parentV
          · simpa only [s,star_one data cyclic d six (by decide +kernel) u corner] using parentU

omit [DecidableRel G.Adj] in
theorem card (p : Chain data a b region u v steps) : region.card = steps+2 := by
  induction p with
  | base edge => simp [edge.ne]
  | attach _ _ fresh _ _ _ _ ih => rw [Finset.card_insert_of_notMem fresh,ih]

/-- Every one-hole field enters. The constructor supplies the geometry,
and the returned witness retains every actual switch and compatible field. -/
theorem route (p : Chain data a b region u v steps)
    (tri : ExceptionalOverlap.Triangular data) (cyclic : data.IsVertexwiseCyclic)
    (connected : G.Connected)
    (planar : (SimpleGraphBridge.rotationHypermap data).Planar)
    (hole : V) (mem : hole ∈ region)
    (C : (FacialHoleExchange.Deleted G hole).Coloring Color) :
    ∃ moves, moves ≤ steps ∧ ∃ w : Witness {a,b} C moves,
      w.switches ≤ steps+1 ∧ ∀ x ∈ w.holes, x ∈ region := by
  obtain ⟨geometry⟩ := p.peeling cyclic
  obtain ⟨moves,bound,w,kept⟩ := geometry.route tri cyclic connected planar hole mem C
  exact ⟨moves,bound,w,Nat.le_trans w.switches_le (Nat.succ_le_succ bound),kept⟩

end Chain

end FourColor.FacialStripRouting
