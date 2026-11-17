import MettapediaFourColor.NativeEarBatchSupply
import MettapediaFourColor.NativeEarConnectorReading

/-!
# Tight native packing supplies an actual even wheel degree profile

All isolated ears are deleted jointly. Each surviving core neighbour loses
exactly one incidence and becomes five-valent; the core has even degree
twice the ear count. The actual core interface remains injective. The odd
budget becomes exactly twice the ear count plus six, and no low fringe
remains. A further wheel quotient is therefore required before reusing the
old low-fringe induction domain.
-/
namespace FourColor.NativeTightEarBatch

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere NativeThreeFringeSupply
open NativeJointEarSupply NativeTightEarInterface

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (core : V) (geometry : Geometry R)
  (degrees : ∀ v, v ≠ core → degree R v = 3 ∨ degree R v = 5 ∨ degree R v = 6)
  (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
  (isolated : ∀ v, v ≠ core → degree R v = 3 → ∀ w, w ≠ core →
    (rotationPrimalGraph R).Adj v w → degree R w = 6)
  (noPair : ∀ d ∈ marked R core, R.rho (R.rho d) ∉ marked R core)
  (tight : (NativeCoreParity.oddOutside R core).card = (threes R core).card + 6)
  (noShared : ¬ Shared R core)

include geometry isolated in
theorem supplied : Nonempty (NativeEarBatch.Form R (threes R core)) := by
  apply NativeEarBatch.supplied R (threes R core) geometry
  · intro v member
    exact (Finset.mem_filter.mp member).2.2
  · intro u first v second edge
    obtain ⟨firstAway,firstThree⟩ := (Finset.mem_filter.mp first).2
    obtain ⟨secondAway,secondThree⟩ := (Finset.mem_filter.mp second).2
    have six := isolated u firstAway firstThree v secondAway edge
    omega

variable (F : NativeEarBatch.Form R (threes R core))

def marker : F.Vertex := (F.covers core (by simp [threes])).choose

theorem marker_value : F.vertexMap (marker R core F) = core :=
  (F.covers core (by simp [threes])).choose_spec

include geometry degrees remote tight in
theorem core_degree : degree F.map (marker R core F) = 2 * (threes R core).card := by
  have balance := F.degree_balance (marker R core F)
  rw [marker_value] at balance
  have all : (threes R core).filter (fun u => (rotationPrimalGraph R).Adj u core) =
      threes R core := by
    apply Finset.filter_eq_self.mpr
    intro v member
    obtain ⟨away,three⟩ := (Finset.mem_filter.mp member).2
    exact (NativeTightEarPacking.near R core remote v away three).symm
  rw [all,NativeTightEarPacking.core_degree R core geometry degrees tight] at balance
  omega

include geometry degrees remote isolated noShared in
theorem outside_degrees (v : F.Vertex) (away : v ≠ marker R core F) :
    degree F.map v = 5 ∨ degree F.map v = 6 := by
  have originalAway : F.vertexMap v ≠ core := fun same => away (F.vertexInjective
    (same.trans (marker_value R core F).symm))
  have notThree : degree R (F.vertexMap v) ≠ 3 := fun three => F.survives v
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,originalAway,three⟩)
  have bound := NativeEarConnectorReading.neighbour_count R core geometry remote noShared
    (F.vertexMap v) originalAway
  have balance := F.degree_balance v
  by_cases zero : ((threes R core).filter
      (fun u => (rotationPrimalGraph R).Adj u (F.vertexMap v))).card = 0
  · rw [zero,Nat.add_zero] at balance
    rcases degrees (F.vertexMap v) originalAway with h | h | h
    · exact (notThree h).elim
    · exact Or.inl (balance.trans h)
    · exact Or.inr (balance.trans h)
  · have positive : ((threes R core).filter
        (fun u => (rotationPrimalGraph R).Adj u (F.vertexMap v))).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨u,member⟩ := positive
    obtain ⟨kept,edge⟩ := Finset.mem_filter.mp member
    obtain ⟨earAway,three⟩ := (Finset.mem_filter.mp kept).2
    have six := isolated u earAway three (F.vertexMap v) originalAway edge
    exact Or.inl (by omega)

include geometry degrees remote isolated noPair tight noShared in
theorem neighbour_degree (v : F.Vertex)
    (edge : (rotationPrimalGraph F.map).Adj (marker R core F) v) : degree F.map v = 5 := by
  have sourceEdge := (F.adjacency _ _).mp edge
  rw [marker_value] at sourceEdge
  have originalAway : F.vertexMap v ≠ core := sourceEdge.ne.symm
  obtain ⟨d,source,label⟩ := sourceEdge
  rcases NativeTightEarInterface.covered R core geometry isolated degrees remote noPair tight
    d source with atEar | ⟨a,member,right,same⟩
  · have three : degree R (F.vertexMap v) = 3 := by
      rw [← label]
      exact (marked_data R core d atEar).2
    exact (F.survives v (Finset.mem_filter.mpr ⟨Finset.mem_univ _,originalAway,three⟩)).elim
  · have six : degree R (F.vertexMap v) = 6 := by
      rw [← label,← same]
      exact connector_six R core geometry isolated a member right
    have ear : target R a ∈ threes R core := by
      obtain ⟨src,three⟩ := marked_data R core a member
      have away : target R a ≠ core := by
        have ne := (R.no_self_loops a).symm
        rwa [src] at ne
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,away,three⟩
    have near : (rotationPrimalGraph R).Adj (target R a) (F.vertexMap v) := by
      rw [← label,← same]
      exact connector_edge R geometry a right
    have positive : 0 < ((threes R core).filter
        (fun u => (rotationPrimalGraph R).Adj u (F.vertexMap v))).card :=
      Finset.card_pos.mpr ⟨target R a,Finset.mem_filter.mpr ⟨ear,near⟩⟩
    have bound := NativeEarConnectorReading.neighbour_count R core geometry remote noShared
      (F.vertexMap v) originalAway
    have balance := F.degree_balance v
    omega

include geometry degrees remote isolated noPair tight noShared in
theorem core_injective : Set.InjOn (target F.map)
    {d | F.map.vertOf d = marker R core F} := by
  have simple : Set.InjOn (target R) {d | R.vertOf d = core} := by
    rcases NativeTightEarInterface.supplied R core geometry isolated degrees remote noPair tight
      with bad | done
    · exact (noShared bad).elim
    · exact done
  intro a ha b hb same
  apply F.injective
  apply simple
  · exact (F.source_preserved a).symm.trans
      ((congrArg F.vertexMap ha).trans (marker_value R core F))
  · exact (F.source_preserved b).symm.trans
      ((congrArg F.vertexMap hb).trans (marker_value R core F))
  · have observed := congrArg F.vertexMap same
    simp only [target] at observed ⊢
    rw [F.source_preserved,F.source_preserved,F.edge_preserved,F.edge_preserved] at observed
    exact observed

include geometry degrees remote isolated tight noShared in
theorem odd_exact : (NativeCoreParity.oddOutside F.map (marker R core F)).card =
    2 * (threes R core).card + 6 := by
  have profile : ∀ v, v ≠ marker R core F →
      degree F.map v = 3 ∨ degree F.map v = 5 ∨ degree F.map v = 6 := by
    intro v away
    exact Or.inr (outside_degrees R core geometry degrees remote isolated noShared F v away)
  have empty : threes F.map (marker R core F) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v member
    obtain ⟨away,three⟩ := (Finset.mem_filter.mp member).2
    rcases outside_degrees R core geometry degrees remote isolated noShared F v away
      with five | six <;> omega
  have balance := NativeThreeFringeSupply.curvature_balance F.map (marker R core F)
    F.geometry profile
  rw [empty,Finset.card_empty,core_degree R core geometry degrees remote tight F] at balance
  omega

include geometry degrees remote isolated noShared in
theorem no_low_fringe : ¬ ∃ v,
    (rotationPrimalGraph F.map).Adj (marker R core F) v ∧ degree F.map v ≤ 4 := by
  rintro ⟨v,edge,low⟩
  rcases outside_degrees R core geometry degrees remote isolated noShared F v edge.ne.symm
    with five | six <;> omega

omit F in
include geometry degrees remote isolated noPair tight noShared in
theorem reduction (positive : (threes R core).Nonempty) :
    ∃ F : NativeEarBatch.Form R (threes R core),
      degree F.map (marker R core F) = 2 * (threes R core).card ∧
      (∀ v, v ≠ marker R core F → degree F.map v = 5 ∨ degree F.map v = 6) ∧
      (∀ v, (rotationPrimalGraph F.map).Adj (marker R core F) v → degree F.map v = 5) ∧
      Set.InjOn (target F.map) {d | F.map.vertOf d = marker R core F} ∧
      (NativeCoreParity.oddOutside F.map (marker R core F)).card =
        2 * (threes R core).card + 6 ∧
      (¬ ∃ v, (rotationPrimalGraph F.map).Adj (marker R core F) v ∧ degree F.map v ≤ 4) ∧
      Nat.card F.map.D < Nat.card R.D ∧
      ∀ colour : (rotationPrimalGraph F.map).Coloring (Fin 4),
        ∃ full : (rotationPrimalGraph R).Coloring (Fin 4),
          ∀ v, full (F.vertexMap v) = colour v := by
  obtain ⟨F⟩ := supplied R core geometry isolated
  exact ⟨F,core_degree R core geometry degrees remote tight F,
    outside_degrees R core geometry degrees remote isolated noShared F,
    neighbour_degree R core geometry degrees remote isolated noPair tight noShared F,
    core_injective R core geometry degrees remote isolated noPair tight noShared F,
    odd_exact R core geometry degrees remote isolated tight noShared F,
    no_low_fringe R core geometry degrees remote isolated noShared F,
    NativeEarBatch.strict R (threes R core) F positive,F.reconstruct⟩

end
end FourColor.NativeTightEarBatch
