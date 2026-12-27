import MettapediaFourColor.StraightSchedule

/-!
# Exact compatibility and reconstruction for finitely many requested switches
-/
namespace FourColor.Augment.Local.Straight
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

open FourColor.Augment.Local.Port
attribute [local instance] Classical.propDecidable
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {V : Type} {H : SimpleGraph V} {p q : V → Ink} {d : Ink}

namespace Window
variable {s : Window H}

variable {I : Type} {site : I → V} {delta : I → Ink}

theorem consistent_of_walk (ok : Vertex.Proper H p) (e : Walk H p q d)
    (answer : ∀ i, q (site i) = p (site i) + delta i) :
    Consistent H p d site delta := by
  intro i j h
  obtain ⟨valid,within⟩ := walk ok e
  have a := within.preserve valid h
  rw [answer i,answer j,add_add_add_comm] at a
  exact (ink_zero _ _).mp (add_left_cancel (a.trans (add_zero _).symm))

theorem prescribed (ok : Vertex.Proper H p) (choice : ∀ i, delta i = 0 ∨ delta i = d)
    (l : List I) (all : ∀ i, i ∈ l) :
    Consistent H p d site delta ↔
      ∃ moves : List V, moves.length ≤ l.length ∧
        ∀ i, perform H d p moves (site i) = p (site i) + delta i := by
  constructor
  · intro h
    obtain ⟨m,b,c⟩ := schedule ok choice h l
    exact ⟨m,b,fun i => c i (all i)⟩
  rintro ⟨m,_,a⟩
  exact consistent_of_walk ok (perform_walk m) a

def tip (s : Window H) : Fin 4 → V := ![s.u,s.v,s.j,s.k]

/-- At the rail difference, each side switches together. At the
difference across the back, the two far tips switch together. -/
def Allowed (s : Window H) (p : V → Ink) (d : Ink) (m : Fin 4 → Ink) :=
  (d = p s.u + p s.j → m 0 = m 2 ∧ m 1 = m 3) ∧
  (d = p s.j + p s.b → m 2 = m 3)

theorem necessary {m : Fin 4 → Ink} (e : s.Paired p)
    (same : Consistent H p d s.tip m) : s.Allowed p d m := by
  constructor
  · rintro rfl
    refine ⟨same 0 2 ?_,same 1 3 ?_⟩
    · exact (show (Vertex.chains H p (p s.u + p s.j)).Adj s.u s.j from
        ⟨s.uj,rfl⟩).reachable
    exact (show (Vertex.chains H p (p s.u + p s.j)).Adj s.v s.k from
      ⟨s.kv.symm,by rw [e.1,e.2]⟩).reachable
  rintro rfl
  have a : (Vertex.chains H p (p s.j + p s.b)).Adj s.j s.b := ⟨s.jb,rfl⟩
  have b : (Vertex.chains H p (p s.j + p s.b)).Adj s.b s.k :=
    ⟨s.bk,by rw [e.2,add_comm]⟩
  exact same 2 3 (a.reachable.trans b.reachable)

end Window

end
end FourColor.Augment.Local.Straight
