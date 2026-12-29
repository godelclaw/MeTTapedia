import MettapediaFourColor.LocalPortTrailPaths

/-!
# Simple paths give finite witnesses of a cut
-/
namespace FourColor.Augment.Local.Port.Vertex.Trail
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Port.Dual Dual.Moment RimWord
open Crown (ink)
open Wheel.Parallel.Ternary.ThreeFives.Diameter
open Chamber.Layer
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {k : ℕ} [NeZero k] {z : Fin k → W}

variable {i j : Fin k} {x y : W} {c : W → F2}

private theorem flat (w : (graph H c).Walk x y) :
    ∀ v ∈ w.support, c v = c x := by
  induction w with
  | nil => simp
  | @cons a b _ e w ih =>
    intro v h
    rcases List.mem_cons.mp h with rfl|u
    · rfl
    exact (ih _ u).trans e.2.symm

theorem path_of_link (r : (graph H c).Reachable x y) :
    ∃ w : H.Path x y, ∀ v ∈ w.val.support, c v = c x := by
  obtain ⟨w,ok⟩ := r.exists_isPath
  have sub : graph H c ≤ H := fun _ _ e => e.1
  have eq := w.support_mapLe_eq_support sub
  refine ⟨⟨w.mapLe sub,Walk.IsPath.mk' (by rw [eq]; exact ok.support_nodup)⟩,?_⟩
  change ∀ v ∈ (w.mapLe sub).support, _
  rw [eq]
  exact flat w

theorem link_of_path {a : F2} (w : H.Walk x y)
    (h : ∀ v ∈ w.support, c v = a) : (graph H c).Reachable x y := by
  induction w with
  | nil => exact .rfl
  | @cons x u _ e w ih =>
    have t : ∀ v ∈ w.support, c v = a := fun v m => h v (List.mem_cons_of_mem _ m)
    have val := (h x (List.mem_cons_self ..)).trans (t _ w.start_mem_support).symm
    exact (show (graph H c).Adj x u from ⟨e,val⟩).reachable.trans (ih t)

/-- Two paths of opposite bits on the two shores. Either can have length zero. -/
structure Bridge (H : SimpleGraph W) (z : Fin k → W) (i j : Fin k) where
  l : Fin k
  r : Fin k
  apart : l ≠ r
  split : ¬ (between l r i ↔ between l r j)
  start : F2
  stop : F2
  diff : start ≠ stop
  first : H.Path (z l) (z (r+1))
  second : H.Path (z (l+1)) (z r)

def Bridge.pin (t : Bridge H z i j) (v : W) (b : F2) :=
  v ∈ t.first.val.support ∧ b = t.start ∨ v ∈ t.second.val.support ∧ b = t.stop

theorem bridge (disk : PlanarCuts H z) :
    ¬ (graph H c).Reachable (z i) (z j) ↔
      ∃ t : Bridge H z i j, ∀ v b, t.pin v b → c v = b := by
  rw [separate_iff disk]
  constructor
  · rintro ⟨l,r,ne,sep,d,s,u⟩
    obtain ⟨x,hx⟩ := path_of_link s
    obtain ⟨y,hy⟩ := path_of_link u
    refine ⟨⟨l,r,ne,sep,_,_,d,x,y⟩,?_⟩
    rintro v _ (⟨e,rfl⟩|⟨e,rfl⟩)
    · exact hx _ e
    exact hy _ e
  rintro ⟨t,covers⟩
  have a : ∀ v ∈ t.first.val.support, c v = t.start :=
    fun v h => covers v _ (.inl ⟨h,rfl⟩)
  have b : ∀ v ∈ t.second.val.support, c v = t.stop :=
    fun v h => covers v _ (.inr ⟨h,rfl⟩)
  refine ⟨t.l,t.r,t.apart,t.split,?_,link_of_path _ a,link_of_path _ b⟩
  rw [a _ t.first.val.start_mem_support,b _ t.second.val.start_mem_support]
  exact t.diff

end
end FourColor.Augment.Local.Port.Vertex.Trail
