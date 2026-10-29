import MettapediaFourColor.RotationStarArc

/-!
# Bypassing one or two consecutive removed neighbours

Consecutive vertices of a complete cyclic star are adjacent in a triangular
rotation. Removing one neighbour, or a facially consecutive pair, leaves
one actual path joining every surviving neighbour. The removed region is
arbitrary; its intersection with this star is specified exactly.
-/

namespace FourColor.RotationStarBypass

open SimpleGraph
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap ExceptionalCoreOrientation

variable {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
  (data : Data G) (tri : Triangular data)
  (cyclic : data.IsVertexwiseCyclic) (removed : Set V)

include cyclic in
private theorem position (base : G.Dart) (v : G.neighborSet base.fst) :
    ∃ p < G.degree base.fst, RotationStarArc.point data base p = v.val := by
  obtain ⟨p,bound,same⟩ := FacialStarCompletion.covers data cyclic base
    (⟨(base.fst,v.val),v.property⟩ : G.Dart) rfl
  exact ⟨p,bound,congrArg (fun d : G.Dart => d.snd) same⟩

include tri in
omit [Finite V] in
private theorem join_interval (base : G.Dart) (a b : ℕ)
    (left : a ≤ b)
    (inside : ∀ p, a ≤ p → p ≤ b → RotationStarArc.point data base p ∉ removed) :
    (G.induce removedᶜ).Reachable
      ⟨RotationStarArc.point data base a,inside a le_rfl left⟩
      ⟨RotationStarArc.point data base b,inside b left le_rfl⟩ :=
  RotationStarArc.reachable data tri base removedᶜ a b left inside

include tri cyclic in
/-- Every surviving neighbour is joined in the retained induced graph. -/
theorem one (base : G.Dart)
    (only : ∀ v, G.Adj base.fst v → (v ∈ removed ↔ v = base.snd))
    (u v : ↥(removedᶜ)) (hu : G.Adj base.fst u.val) (hv : G.Adj base.fst v.val) :
    (G.induce removedᶜ).Reachable u v := by
  obtain ⟨p,hp,ep⟩ := position data cyclic base ⟨u,hu⟩
  obtain ⟨q,hq,eq⟩ := position data cyclic base ⟨v,hv⟩
  have positive (k : ℕ) (value : RotationStarArc.point data base k ∉ removed) : 1 ≤ k := by
    by_contra small
    have zero : k = 0 := by omega
    subst k
    exact value ((only base.snd base.adj).mpr rfl)
  have pp : 1 ≤ p := positive p (ep ▸ u.property)
  have pq : 1 ≤ q := positive q (eq ▸ v.property)
  have live (k : ℕ) (lower : 1 ≤ k) (upper : k < G.degree base.fst) :
      RotationStarArc.point data base k ∉ removed := by
    intro dead
    have edge := (WheelNeighborhood.around data base k).adj
    rw [WheelNeighborhood.around_fst] at edge
    have same := (only _ edge).mp dead
    have zero : RotationStarArc.point data base 0 = base.snd := rfl
    have index := RotationStarArc.point_injective data base cyclic (p := k) (q := 0) upper
      base.adj.degree_pos_left (same.trans zero.symm)
    omega
  by_cases order : p ≤ q
  · have path := join_interval data tri removed base p q order
      (fun k lower upper => live k (by omega) (by omega))
    simpa only [ep,eq] using path
  · have path := join_interval data tri removed base q p (by omega)
      (fun k lower upper => live k (by omega) (by omega))
    simpa only [ep,eq] using path.symm

include tri cyclic in
/-- The specified facial corner places the second removed neighbour
immediately before the first one in the complete star. -/
theorem two (base : G.Dart) (other : V)
    (corner : Corner data base.fst other base.snd)
    (only : ∀ v, G.Adj base.fst v → (v ∈ removed ↔ v = base.snd ∨ v = other))
    (u v : ↥(removedᶜ)) (hu : G.Adj base.fst u.val) (hv : G.Adj base.fst v.val) :
    (G.induce removedᶜ).Reachable u v := by
  have degree : 0 < G.degree base.fst := base.adj.degree_pos_left
  have last : RotationStarArc.point data base (G.degree base.fst - 1) = other := by
    have previous := FacialStarCompletion.pow_pred data cyclic base
    have turn : data.vertexRotation
        (⟨(base.fst,other),corner.1⟩ : G.Dart) = base := corner.2.2
    change ((data.vertexRotation ^ (G.degree base.fst - 1)) base).snd = other
    rw [previous,← turn,Equiv.symm_apply_apply]
  have live (k : ℕ) (lower : 1 ≤ k) (upper : k + 1 < G.degree base.fst) :
      RotationStarArc.point data base k ∉ removed := by
    intro dead
    have edge := (WheelNeighborhood.around data base k).adj
    rw [WheelNeighborhood.around_fst] at edge
    rcases (only _ edge).mp dead with first | second
    · have index := RotationStarArc.point_injective data base cyclic
        (p := k) (q := 0) (by omega) degree
        (first : RotationStarArc.point data base k = RotationStarArc.point data base 0)
      omega
    · have index := RotationStarArc.point_injective data base cyclic
        (p := k) (q := G.degree base.fst - 1) (by omega) (by omega)
        (second.trans last.symm)
      omega
  have bounds (k : ℕ) (upper : k < G.degree base.fst)
      (kept : RotationStarArc.point data base k ∉ removed) :
      1 ≤ k ∧ k + 1 < G.degree base.fst := by
    constructor
    · by_contra small
      have zero : k = 0 := by omega
      subst k
      exact kept ((only base.snd base.adj).mpr (Or.inl rfl))
    · by_contra high
      have index : k = G.degree base.fst - 1 := by omega
      have dead : RotationStarArc.point data base k = other := index ▸ last
      exact kept ((only _ (by
        have edge := (WheelNeighborhood.around data base k).adj
        rwa [WheelNeighborhood.around_fst] at edge)).mpr (Or.inr dead))
  obtain ⟨p,hp,ep⟩ := position data cyclic base ⟨u,hu⟩
  obtain ⟨q,hq,eq⟩ := position data cyclic base ⟨v,hv⟩
  have bp := bounds p hp (ep ▸ u.property)
  have bq := bounds q hq (eq ▸ v.property)
  by_cases order : p ≤ q
  · have path := join_interval data tri removed base p q order
      (fun k lower upper => live k (by omega) (by omega))
    simpa only [ep,eq] using path
  · have path := join_interval data tri removed base q p (by omega)
      (fun k lower upper => live k (by omega) (by omega))
    simpa only [ep,eq] using path.symm

end FourColor.RotationStarBypass
