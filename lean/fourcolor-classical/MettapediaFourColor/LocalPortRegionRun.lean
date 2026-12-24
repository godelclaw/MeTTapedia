import MettapediaFourColor.LocalPortRegionAlternation

/-!
# Walks keeping one exterior choice at every turn

At each stage two full matchings witness the present mark. Only
the earlier matching is replaced. The rule specifies no other free
phases. It can be repeated on any facial pentagon of a residual map.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {K : SimpleGraph V} [DecidableRel K.Adj]
  {D : Data K} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem) (g : Geometry K)
  {F H M C : SimpleGraph V} {p : Face D → Ink} {i j k l x y : V}
namespace Five
variable {w : Fin 5 → V} {a b : Fin 5} {N : SimpleGraph V}

variable {m : V} {z : V → F2} {U : Finset V}

def Facial (D : Data K) (w : Fin 5 → V) :=
  ∀ a, Local.Rim K (around D) (w a) (w (a+1)) (w (a+2)) (w (a+3)) (w (a+4))

omit [Fintype V] [DecidableEq V] in
theorem facial (u : Local.Rim K (around D) i j k l m) : Facial D ![i,j,k,l,m] := by
  intro a
  fin_cases a
  · exact u
  · exact u.step
  · exact u.step.step
  · exact u.step.step.step
  exact u.step.step.step.step

include sphere g in
theorem Facial.cycle (r : Facial D w) : Cycle K w :=
  ⟨fun a => (r a).ij,fun a => (r a).ik (around_rho D sphere g)⟩

structure Stage (K : SimpleGraph V) (w : Fin 5 → V) where
  pos : Fin 5
  old : SimpleGraph V
  now : SimpleGraph V
  pair : Partner K now old (w pos) (w (pos + 1))
  openNext : Site K now (w (pos + 2)) (w (pos + 3))

omit [Fintype V] [DecidableEq V] [DecidableRel K.Adj] in
theorem Stage.active (s : Stage K w) : Active K s.now w s.pos := ⟨⟨_,s.pair⟩,s.openNext⟩

structure Follows (D : Data K) (s t : Stage K w) : Prop where
  mark : t.pos = s.pos + 2
  keep : t.old = s.now
  hold : Same s.old t.now (around D (w (s.pos + 4)) (w s.pos))

include sphere g in
theorem progress (r : Facial D w) (state : Residual K (around D) z U) (s : Stage K w) :
    ∃ t, Follows D s t := by
  obtain ⟨_,q⟩ := s.openNext
  obtain ⟨N,t,h⟩ := protected_step sphere g (r s.pos) s.pair (state.sites s.pair).1 q
  have act := step g (r.cycle sphere g) s.active t (state.sites t.symm).1
  exact ⟨⟨s.pos+2,s.now,N,by rw [add_assoc]; exact t.symm,act.2⟩,rfl,rfl,h⟩

def Run (D : Data K) (X : ℕ → Stage K w) := ∀ n, Follows D (X n) (X (n+1))

include sphere g in
theorem run_from (r : Facial D w) (state : Residual K (around D) z U) (s : Stage K w) :
    ∃ X, Run D X ∧ X 0 = s := by
  choose f hf using progress sphere g r state
  refine ⟨fun n => f^[n] s,?_,rfl⟩
  intro n
  change Follows D (f^[n] s) (f^[Nat.succ n] s)
  rw [Function.iterate_succ_apply']
  exact hf _

include sphere g in
theorem start (r : Facial D w) (state : Residual K (around D) z U) (a : Fin 5) :
    ∃ X : ℕ → Stage K w, Run D X ∧ (X 0).pos = a := by
  obtain ⟨F,u,v⟩ := supply g (r.cycle sphere g) state a
  obtain ⟨H,t⟩ := u
  obtain ⟨X,p,h⟩ := run_from sphere g r state ⟨a,H,F,t,v⟩
  exact ⟨X,p,by rw [h]⟩

variable {s t : Stage K w}

omit [Fintype V] [DecidableEq V] in
theorem Follows.pair (u : Follows D s t) :
    Partner K s.now t.now (w (s.pos + 2)) (w (s.pos + 3)) := by
  have h := t.pair.symm
  rw [u.keep,u.mark,add_assoc] at h
  exact h

end Five

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
