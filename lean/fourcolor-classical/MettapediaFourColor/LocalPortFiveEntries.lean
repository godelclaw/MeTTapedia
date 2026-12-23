import MettapediaFourColor.LocalPortReturnTour

/-!
# Five mobile positions from ordinary one-edge openings

Missed positions are independent. If there are three, the clockwise
gaps must be 2,2,3 in some order. A handoff at the start of the two
successive gaps of size two reaches one of the other missed positions.
-/
namespace FourColor.Augment.Local.Port.Dual
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24OrbitFaceCyclicOrder GoertzelV24BridgelessFaceTwoSided
open GoertzelV24TwoDefectParity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
  {u : Face D} {m n : G.Dart} {p q : Face D → Ink} {f h : Sym2 V → Ink}

open RimWord Seven
variable {d : I → G.Dart} {w : W}
namespace Cycle

private theorem spacing : ∀ i j k : I, i ≠ j → i ≠ k → j ≠ k →
    let s : Finset I := {i,j,k}
    ∃ r ∈ s, r+1 ∈ s ∨ (r+2 ∈ s ∧ r+4 ∈ s) := by
  decide +kernel

variable (g : Geometry G)
include sphere g

theorem neighbours (c : Cycle D u d) (o : Opened G (d 0).fst (d 0).snd f)
    (miss : ¬ mobile D u (d 0)) :
    mobile D u (d 1) ∧ mobile D u (d 6) ∧
      (mobile D u (d 2) ∨ mobile D u (d 3)) ∧ (mobile D u (d 2) ∨ mobile D u (d 4)) ∧
      (mobile D u (d 5) ∨ mobile D u (d 4)) ∧ (mobile D u (d 5) ∨ mobile D u (d 3)) := by
  have few : Few D u (d 0) f :=
    Nat.le_of_lt_succ (lt_of_not_ge fun h => miss ⟨f,o,h⟩)
  obtain ⟨l,r⟩ := Few.exits sphere g c few o
  obtain ⟨a,b,t⟩ := Exit.mobile_sites sphere g l
  obtain ⟨x,y,z⟩ := Exit.mobile_sites sphere g r
  exact ⟨x,a,b,t,y,z⟩

theorem five_positions (c : Cycle D u d)
    (supply : ∀ i, ∃ f, Opened G (d i).fst (d i).snd f) :
    5 ≤ (Finset.univ.filter fun i => mobile D u (d i)).card := by
  have bound : (Finset.univ.filter fun i => ¬ mobile D u (d i)).card ≤ 2 := by
    by_contra! h
    obtain ⟨i,j,k,x,y,z,ij,ik,jk⟩ := Finset.two_lt_card_iff.mp h
    have lack (l : I) (e : l ∈ ({i,j,k} : Finset I)) : ¬ mobile D u (d l) := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at e
      rcases e with rfl|rfl|rfl
      · exact (Finset.mem_filter.mp x).2
      · exact (Finset.mem_filter.mp y).2
      exact (Finset.mem_filter.mp z).2
    obtain ⟨r,m,close⟩ := spacing i j k ij ik jk
    obtain ⟨_,o⟩ := supply r
    have start := lack r m
    rw [← add_zero r] at o start
    obtain ⟨a,_,_,b,_⟩ := neighbours sphere g (reroot c r) o start
    rcases close with u|⟨v,w⟩
    · exact lack _ u a
    exact (not_or.mpr ⟨lack _ v,lack _ w⟩) b
  have size := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i => mobile D u (d i))
  rw [Finset.card_univ,show Fintype.card I = 7 by decide] at size
  omega

theorem five_entries (c : Cycle D u d) (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f) :
    5 ≤ ((rim D u).filter (mobile D u)).card := by
  have bound := five_positions sphere g c (fun i => by
    obtain ⟨_,s⟩ := all _ _ (d i).adj
    exact ⟨_,entry s⟩)
  rw [← Finset.card_image_of_injective _ c.inj] at bound
  refine bound.trans (Finset.card_le_card ?_)
  intro m h
  obtain ⟨i,x,rfl⟩ := Finset.mem_image.mp h
  exact Finset.mem_filter.mpr ⟨(on_rim _).mpr (c.mem _),(Finset.mem_filter.mp x).2⟩

end Cycle


end
end FourColor.Augment.Local.Port.Dual
