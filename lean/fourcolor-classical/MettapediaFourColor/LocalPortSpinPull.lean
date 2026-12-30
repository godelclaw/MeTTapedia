import MettapediaFourColor.LocalPortSpinSurface

/-!
# Transport of a single boundary change under rotation
-/
namespace FourColor.Augment.Local.Port.Vertex.Spin
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
open Cube Loom

variable {V : Type} {H : SimpleGraph V} {p q r u : V → Ink} {B : V → Prop} {x y : V}

def pull (f : Equiv.Perm V) (H : SimpleGraph V) : SimpleGraph V where
  Adj i j := H.Adj (f i) (f j)
  symm := ⟨fun _ _ h => Adj.symm h⟩
  loopless := ⟨fun _ h => Adj.ne h rfl⟩

theorem pull_tie (f : Equiv.Perm V) {a : Ink} :
    (Vertex.chains (pull f H) (p ∘ f) a).Reachable x y ↔
      (Vertex.chains H p a).Reachable (f x) (f y) := by
  constructor
  · intro l
    exact l.map (⟨f,fun m => m⟩ :
      Vertex.chains (pull f H) (p ∘ f) a →g Vertex.chains H p a)
  · intro l
    have d := l.map (⟨f.symm,by
      intro i j m
      change H.Adj (f (f.symm i)) (f (f.symm j)) ∧
        p (f (f.symm i)) + p (f (f.symm j)) = a
      rw [f.apply_symm_apply,f.apply_symm_apply]
      exact m⟩ : Vertex.chains H p a →g Vertex.chains (pull f H) (p ∘ f) a)
    change (Vertex.chains (pull f H) (p ∘ f) a).Reachable (f.symm (f x)) (f.symm (f y)) at d
    simpa only [Equiv.symm_apply_apply] using d

theorem pulled (f : Equiv.Perm V) (h : Vertex.Step H p q) :
    Vertex.Step (pull f H) (p ∘ f) (q ∘ f) := by
  obtain ⟨s,a,i,rfl⟩ := h
  refine ⟨s,a,f.symm i,?_⟩
  funext j
  simp only [Function.comp_apply,Vertex.flip]
  have e := pull_tie (H := H) (p := p) (x := f.symm i) (y := j) (a := s) f
  rw [f.apply_symm_apply] at e
  split_ifs with b c c
  · rfl
  · exact (c (e.mpr b)).elim
  · exact (b (e.mp c)).elim
  · rfl

theorem solitary_pull (f : Equiv.Perm V) (l : ∀ x, B (f x) ↔ B x)
    (h : Solitary H B p q) : Solitary (pull f H) B (p ∘ f) (q ∘ f) := by
  obtain ⟨a,x,⟨b,t⟩,s⟩ := h
  refine ⟨pulled f a,f.symm x,⟨(l _).mp (by simpa using b),?_⟩,?_⟩
  · simpa only [Function.comp_apply,Equiv.apply_symm_apply] using t
  · intro y h
    exact f.injective ((s _ ⟨(l _).mpr h.1,h.2⟩).trans (f.apply_symm_apply x).symm)

theorem full_pull (f : Equiv.Perm V) (l : ∀ x, B (f x) ↔ B x)
    (h : Full B p) : Full B (p ∘ f) := by
  intro a
  obtain ⟨x,b,c⟩ := h a
  exact ⟨f.symm x,(l _).mp (by simpa using b),by simpa using c⟩

end
end FourColor.Augment.Local.Port.Vertex.Spin
