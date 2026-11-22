import MettapediaFourColor.AdjacentTipFanOccurrence

/-!
# One complete quotient colouring reconstructs the adjacent-tip fan

The retained edge forces the two endpoint colours to differ. The paired
path law then chooses every petal colour jointly against the same
complete quotient witness. No Kempe exchange, independent marginal choice
or exterior-dependent success predicate is needed.
-/
namespace FourColor.AdjacentTipFanReconstruction

open SimpleGraph Color PairedFanReconstruction FanDominoRepair
open AdjacentTipFanOccurrence

universe u

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V : Type u} {G : SimpleGraph V} (P : Data G) (C : P.source.Coloring Color)

theorem retained_proper {v w : V} (first : ∀ p, v ≠ P.petal p)
    (second : ∀ p, w ≠ P.petal p) (edge : G.Adj v w) :
    C (P.quotient v) ≠ C (P.quotient w) := by
  apply C.valid
  apply SimpleGraph.map_adj_apply' edge
  intro same
  rcases (SingleClusterQuotient.quotient_eq P.cluster).mp same with equal | both
  · exact edge.ne equal
  · exact P.rigid_independent both.1 both.2 first second edge

theorem outside_hub {v : V} (outside : v ∉ P.cluster) (edge : G.Adj P.hub v) :
    C (P.quotient v) ≠ C none := by
  have distinct : P.quotient v ≠ P.quotient P.hub := by
    rw [P.quotient_inside P.hub_inside]
    exact fun same => outside ((SingleClusterQuotient.quotient_none P.cluster v).mp same)
  have proper := C.valid (SimpleGraph.map_adj_apply' edge.symm distinct)
  simpa only [P.quotient_inside P.hub_inside] using proper

theorem reconstruct : ∃ F : G.Coloring Color, ∀ v,
    (∀ p, v ≠ P.petal p) → F v = C (P.quotient v) := by
  have startAway := outside_hub P C P.start_outside
    ((P.hub_adj _).mpr (Or.inl rfl))
  have finishAway := outside_hub P C P.finish_outside
    ((P.hub_adj _).mpr (Or.inr (Or.inl rfl)))
  have different := retained_proper P C P.start_ne_petal P.finish_ne_petal P.tips_adjacent
  obtain ⟨left,right,path⟩ := FanDominoRepair.reconstruct (C none)
    (C (P.quotient P.start)) (C (P.quotient P.finish))
    (fun i => C (P.quotient (P.free i))) startAway (Or.inl different)
  let petalColor (p : Petal P.pairs) : Color := if p.2 then right p.1 else left p.1
  have avoidsHub (p : Petal P.pairs) : petalColor p ≠ C none := by
    rcases p with ⟨i,b⟩
    cases b
    · exact path.left_hub i
    · exact path.right_hub i
  have avoidsFree (p : Petal P.pairs) : petalColor p ≠ C (P.quotient (P.free p.1)) := by
    rcases p with ⟨i,b⟩
    cases b
    · exact path.left_blocked i
    · exact path.right_blocked i
  have within (p q : Petal P.pairs) (edge : row p q) : petalColor p ≠ petalColor q := by
    rcases p with ⟨i,b⟩
    rcases q with ⟨j,c⟩
    cases b <;> cases c
    · exact edge.elim
    · rcases edge with rfl | previous
      · exact path.pair i
      · exact (path.next j i previous.symm).symm
    · rcases edge with rfl | next
      · exact (path.pair i).symm
      · exact path.next i j next
    · exact edge.elim
  let value (v : V) : Color :=
    if found : ∃ p, P.petal p = v then petalColor found.choose else C (P.quotient v)
  have atPetal (p : Petal P.pairs) : value (P.petal p) = petalColor p := by
    have found : ∃ q, P.petal q = P.petal p := ⟨p,rfl⟩
    have index : found.choose = p := P.petal_injective found.choose_spec
    simp only [value,dite_eq_left found,index]
  have kept (v : V) (away : ∀ p, v ≠ P.petal p) : value v = C (P.quotient v) := by
    have absent : ¬ ∃ p, P.petal p = v := by rintro ⟨p,same⟩; exact away p same.symm
    simp only [value,dite_eq_right absent]
  have atHub : value P.hub = C none := by
    rw [kept P.hub P.hub_ne_petal,
      P.quotient_inside P.hub_inside]
  have petalValid (p : Petal P.pairs) (v : V) (edge : G.Adj (P.petal p) v) :
      value (P.petal p) ≠ value v := by
    rw [atPetal]
    by_cases hub : v = P.hub
    · rw [hub,atHub]
      exact avoidsHub p
    by_cases another : ∃ q, v = P.petal q
    · obtain ⟨q,rfl⟩ := another
      rw [atPetal]
      exact within p q ((P.rim_adj p q).mp edge)
    have away : ∀ q, v ≠ P.petal q := by simpa only [not_exists] using another
    rw [kept v away]
    rcases P.attachments p v edge hub away with hat | free | start | finish
    · rw [P.quotient_inside (P.hat_inside hat)]
      exact avoidsHub p
    · rw [free]
      exact avoidsFree p
    · rcases p with ⟨i,b⟩
      obtain ⟨atFalse,first,rfl⟩ := start
      change b = false at atFalse
      subst b
      exact (path.first i first).symm
    · rcases p with ⟨i,b⟩
      obtain ⟨atTrue,last,rfl⟩ := finish
      change b = true at atTrue
      subst b
      exact path.last i last
  have proper {v w : V} (edge : G.Adj v w) : value v ≠ value w := by
    by_cases first : ∃ p, v = P.petal p
    · obtain ⟨p,rfl⟩ := first
      exact petalValid p w edge
    by_cases second : ∃ p, w = P.petal p
    · obtain ⟨p,rfl⟩ := second
      exact (petalValid p v edge.symm).symm
    have firstAway : ∀ p, v ≠ P.petal p := by simpa only [not_exists] using first
    have secondAway : ∀ p, w ≠ P.petal p := by simpa only [not_exists] using second
    rw [kept v firstAway,kept w secondAway]
    exact retained_proper P C firstAway secondAway edge
  exact ⟨.mk value (fun edge => proper edge),kept⟩

end
end FourColor.AdjacentTipFanReconstruction
