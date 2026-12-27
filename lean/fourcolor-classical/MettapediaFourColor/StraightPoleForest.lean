import MettapediaFourColor.StraightPoleBranches

/-!
# Pruning the graph of nearby large faces
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

open Port.Height.Flood

/-- A nonempty subgraph of minimum degree two in the graph on large
faces joined at distance at most three. -/
def ClosedSet (G : SimpleGraph W) [G.LocallyFinite] (X : Finset W) :=
  X.Nonempty ∧ ∀ v ∈ X, 7 ≤ G.degree v ∧
    ∃ a b, PartnerOf G v a ∧ PartnerOf G v b ∧ a ≠ b ∧ a ∈ X ∧ b ∈ X

def Acyclic (G : SimpleGraph W) [G.LocallyFinite] :=
  ∀ X, ¬ClosedSet G X

def NoShort (G : SimpleGraph W) [G.LocallyFinite] :=
  ∀ X, X.card ≤ 5 → ¬ClosedSet G X

variable {X : Finset W}

theorem ClosedSet.branch (t : ClosedSet G X) (m : x ∈ X) : Branch G x := by
  obtain ⟨d,a,b,u,v,ne,_⟩ := t.2 x m
  exact ⟨d,a,b,u,v,ne⟩

theorem NoShort.free (l : NoShort G) : NoTriangle G := by
  classical
  intro v d a b t u e
  by_contra ne
  have j : PartnerOf G a b := ⟨ne,u.2.1,e⟩
  let X : Finset W := {v,a,b}
  refine l X (by simp [X,t.1,u.1,ne]) ⟨⟨v,by simp [X]⟩,?_⟩
  intro x h
  simp only [X,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl
  · exact ⟨d,a,b,t,u,ne,by simp [X],by simp [X]⟩
  · exact ⟨t.2.1,_,_,t.back d,j,u.1,by simp [X],by simp [X]⟩
  exact ⟨u.2.1,_,_,u.back d,j.back t.2.1,t.1,by simp [X],by simp [X]⟩

theorem Acyclic.short (l : Acyclic G) : NoShort G := fun X _ => l X

theorem Acyclic.clear (l : Acyclic G) : ¬CrowdedHigh G := by
  rintro ⟨Y,n,t⟩
  apply l Y
  refine ⟨n,fun a m => ?_⟩
  obtain ⟨deg,_,b,c,bc,p,q⟩ := t a m
  have side {v} (h : CloseTo G Y a v) : PartnerOf G a v := by
    refine ⟨h.2.1.symm,(t v h.1).1,?_⟩
    rcases h.2.2 with edge|⟨u,i,j⟩
    · exact ⟨.cons edge .nil,by simp⟩
    exact ⟨.cons i (.cons j .nil),by simp⟩
  exact ⟨deg,b,c,side p,side q,bc,p.1,q.1⟩

theorem small_forest [Fintype W] (few : (branches G).card ≤ 3) (free : NoTriangle G) :
    Acyclic G := by
  intro Y t
  obtain ⟨v,m⟩ := t.1
  obtain ⟨d,a,b,u,w,ne,i,j⟩ := t.2 v m
  have other {x} (inside : x ∈ Y) (step : PartnerOf G a x) : x = v := by
    rcases three_only few (t.branch m) (t.branch i) (t.branch j) u.1 w.1 ne
        (t.branch inside) with e|e|e
    · exact e
    · exact (step.1 e.symm).elim
    subst x
    exact (apart_partner free d u w step).elim
  obtain ⟨_,x,y,r,s,h,mx,my⟩ := t.2 a i
  exact h ((other mx r).trans (other my s).symm)

end
end FourColor.Augment.Local.Straight.Surround
