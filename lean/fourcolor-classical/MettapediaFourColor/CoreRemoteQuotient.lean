import MettapediaFourColor.CoreFringeCurvature
import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Remote degrees survive a quotient with one contracted core

Only the core fibre may identify distinct vertices. A vertex remote from
the target core therefore has a unique original vertex and exactly the
same neighbours. In particular, remote degree-five vertices cannot be
created by this operation. This statement concerns the simple graph map;
its native spherical interpretation is a separate obligation for each move.
-/
namespace FourColor.CoreRemoteQuotient

open SimpleGraph

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  (G : SimpleGraph V) [DecidableRel G.Adj] [G.LocallyFinite] (q : V → W) (core : V)
  (H : SimpleGraph W) [DecidableRel H.Adj] [H.LocallyFinite] (mapped : H = G.map q)

def SingleCore : Prop := ∀ u v, q u = q v → u = v ∨ q u = q core

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
theorem singleton (single : SingleCore q core) {u v : V}
    (away : q u ≠ q core) (same : q u = q v) : u = v := by
  rcases single u v same with equal | atCore
  · exact equal
  · exact (away atCore).elim

include mapped

theorem remote_original {u : V} (away : q u ≠ q core)
    (remote : ¬ H.Adj (q core) (q u)) :
    u ≠ core ∧ ¬ G.Adj core u := by
  refine ⟨fun same => away (congrArg q same),?_⟩
  intro edge
  apply remote
  rw [mapped]
  exact map_adj_apply' edge away.symm

theorem neighbour_away {u v : V} (away : q u ≠ q core)
    (remote : ¬ H.Adj (q core) (q u)) (edge : G.Adj u v) :
    q v ≠ q core := by
  intro same
  apply remote
  rw [mapped,← same]
  exact map_adj_apply' edge.symm (same ▸ away.symm)

def neighbourEquiv (single : SingleCore q core) {u : V}
    (away : q u ≠ q core) (remote : ¬ H.Adj (q core) (q u)) :
    G.neighborSet u ≃ H.neighborSet (q u) :=
  Equiv.ofBijective
    (fun v => ⟨q v, by
      rw [mapped]
      exact map_adj_apply' v.property (fun same =>
        v.property.ne (singleton q core single away same))⟩)
    (by
      constructor
      · intro a b same
        apply Subtype.ext
        apply singleton q core single
          (neighbour_away G q core H mapped away remote a.property)
        exact congrArg Subtype.val same
      · rintro ⟨w,adjacent⟩
        rw [mapped] at adjacent
        obtain ⟨distinct,a,b,edge,ha,hb⟩ := adjacent
        have equal : u = a := singleton q core single away ha.symm
        subst a
        exact ⟨⟨b,edge⟩,Subtype.ext hb⟩)

theorem degree (single : SingleCore q core) {u : V}
    (away : q u ≠ q core) (remote : ¬ H.Adj (q core) (q u)) :
    H.degree (q u) = G.degree u := by
  rw [← SimpleGraph.card_neighborSet_eq_degree,
    ← SimpleGraph.card_neighborSet_eq_degree]
  exact (Fintype.card_congr (neighbourEquiv G q core H mapped single away remote)).symm

theorem remote_minimum (single : SingleCore q core) (onto : Function.Surjective q)
    (lower : ∀ u, u ≠ core → ¬ G.Adj core u → 5 ≤ G.degree u) :
    ∀ w, w ≠ q core → ¬ H.Adj (q core) w → 5 ≤ H.degree w := by
  intro w away remote
  obtain ⟨u,rfl⟩ := onto w
  obtain ⟨different,notAdjacent⟩ := remote_original G q core H mapped away remote
  rw [degree G q core H mapped single away remote]
  exact lower u different notAdjacent

theorem remote_fives (single : SingleCore q core) (onto : Function.Surjective q) :
    (CoreFringeCurvature.remoteFive H (q core)).card ≤
      (CoreFringeCurvature.remoteFive G core).card := by
  let preimage : W → V := Function.surjInv onto
  have right : ∀ w, q (preimage w) = w := Function.surjInv_eq onto
  apply Finset.card_le_card_of_injOn preimage
  · intro w member
    have facts := (Finset.mem_filter.mp member).2
    rcases facts with ⟨away,remote,five⟩
    have away' : q (preimage w) ≠ q core := by simpa only [right] using away
    have remote' : ¬ H.Adj (q core) (q (preimage w)) := by
      simpa only [right] using remote
    obtain ⟨different,notAdjacent⟩ := remote_original G q core H mapped away' remote'
    have sameDegree := degree G q core H mapped single away' remote'
    rw [right,five] at sameDegree
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,different,notAdjacent,sameDegree.symm⟩
  · intro a _ b _ same
    have mapped := congrArg q same
    simpa only [right] using mapped

end
end FourColor.CoreRemoteQuotient
