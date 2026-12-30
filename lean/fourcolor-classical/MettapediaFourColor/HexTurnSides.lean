import MettapediaFourColor.HexTurnPalettes

/-!
# The six sides of a hole as edges of the original graph
-/
namespace FourColor.HexTurn.Net
open SimpleGraph Finset Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

variable {V : Type} {G : SimpleGraph V} {D : V → Prop} {l : V → F2}

abbrev Sides (G : SimpleGraph V) (D : V → Prop) := Side (Face G D)

def twist {I : Type} (f : I → Bool) (e : Side I) : Side I :=
  if f e.1 then e else reverseSide e

theorem twist_back {I : Type} (f : I → Bool) (e : Side I) :
    twist f (twist f e) = e := by
  have E : (reverseSide e).1 = e.1 := rfl
  cases h : f e.1 <;> simp [twist,h,E,reverse_twice]

theorem twist_inj {I : Type} (f : I → Bool) : Function.Injective (twist f) :=
  (show Function.Involutive (twist f) from twist_back f).injective

variable (p : Panels G D)

def Panels.site (e : Sides G D) := p.mark e.1 e.2.1

def Panels.endOne (e : Sides G D) := p.one e.1 e.2.1

def Panels.endTwo (e : Sides G D) :=
  p.two e.1 (if e.2.2 then step (step e.2.1) else step e.2.1)

def Panels.border (e : Sides G D) : Sym2 V := s(p.endOne e,p.endTwo e)

theorem Panels.edges (link : ∀ x, D x → Link G x) (e : Sides G D) :
    G.Adj (p.site e) (p.endOne e) ∧ G.Adj (p.site e) (p.endTwo e) ∧
    G.Adj (p.endOne e) (p.endTwo e) := by
  rcases e with ⟨i,r,d⟩
  have t := p.read i r
  have h := t.flanks (link _ t.first.inside)
  cases d
  · exact ⟨t.first.adj.2.2.1,t.first.adj.2.2.2.1,h.1⟩
  exact ⟨t.first.adj.2.2.1,t.first.adj.2.2.2.2,h.2.1⟩

theorem Panels.border_inj (link : ∀ x, D x → Link G x) {e f : Sides G D}
    (m : p.site e = p.site f) (s : p.border e = p.border f) : e = f := by
  rcases e with ⟨i,r,d⟩
  rcases f with ⟨j,t,q⟩
  obtain ⟨rfl,rfl⟩ := p.same m
  have eq : p.endTwo (i,r,d) = p.endTwo (i,r,q) := by
    rcases Sym2.eq_iff.mp s with h|h
    · exact h.2
    exact h.2.trans h.1
  have ne := ((p.read i r).flanks (link _ (p.marked i r))).2.2
  cases d <;> cases q
  · rfl
  · exact (ne eq).elim
  · exact (ne eq.symm).elim
  rfl

theorem Panels.sees {x u v : V} (dx : D x) (nu : ¬ D u) (nv : ¬ D v)
    (xu : G.Adj x u) (xv : G.Adj x v) (uv : G.Adj u v) :
    ∃ e, p.site e = x ∧ p.border e = s(u,v) := by
  obtain ⟨i,r,rfl⟩ := p.position _ dx
  rcases (p.read i r).exterior xu xv nu nv uv with ⟨rfl,e|e⟩|⟨rfl,e|e⟩
  · exact ⟨(i,r,false),rfl,by rw [e]; rfl⟩
  · exact ⟨(i,r,true),rfl,by rw [e]; rfl⟩
  · exact ⟨(i,r,false),rfl,by rw [e]; exact Sym2.eq_swap⟩
  exact ⟨(i,r,true),rfl,by rw [e]; exact Sym2.eq_swap⟩

end
end FourColor.HexTurn.Net
