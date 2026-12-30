import MettapediaFourColor.HexTurnSides

/-!
# Pairing the two incidences of every outside edge
-/
namespace FourColor.HexTurn.Net
open SimpleGraph Finset Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

variable {V : Type} {G : SimpleGraph V} {D : V → Prop} {l : V → F2}

variable (p : Panels G D)

theorem Panels.off (e : Sides G D) : ¬ D (p.endOne e) ∧ ¬ D (p.endTwo e) := by
  rcases e with ⟨i,r,t⟩
  have h := (p.read i r).first
  cases t
  · exact ⟨h.one,h.north⟩
  exact ⟨h.one,h.south⟩

theorem Panels.visible {e f : Sides G D} (link : ∀ x, D x → Link G x)
    (b : p.border e = p.border f) :
    G.Adj (p.endOne e) (p.site f) ∧ G.Adj (p.endTwo e) (p.site f) := by
  obtain ⟨u,v,_⟩ := p.edges link f
  rcases Sym2.eq_iff.mp b with ⟨a,c⟩|⟨a,c⟩
  · exact ⟨a.symm ▸ u.symm,c.symm ▸ v.symm⟩
  exact ⟨a.symm ▸ v.symm,c.symm ▸ u.symm⟩

theorem Panels.other (link : ∀ x, Link G x) (cov : Covered G D)
    (e : Sides G D) : ∃! f, f ≠ e ∧ p.border e = p.border f := by
  have m : ∀ x, D x → Link G x := fun x _ => link x
  obtain ⟨a,b,c⟩ := p.edges m e
  obtain ⟨h,k⟩ := p.off e
  obtain ⟨x,n,u,v,t⟩ := (link _).opposite c a.symm b.symm
  have dx := ((cov c v u.symm).resolve_left h).resolve_left k
  obtain ⟨f,s,r⟩ := p.sees dx h k u.symm v.symm c
  refine ⟨f,⟨fun eq => n (s.symm.trans (congrArg _ eq)),r.symm⟩,?_⟩
  rintro d ⟨nd,w⟩
  obtain ⟨l,g⟩ := p.visible m w
  have q := (t (p.site d) l g).resolve_left (fun eq => nd (p.border_inj m eq w.symm))
  exact p.border_inj m (q.trans s.symm) (w.symm.trans r.symm)

variable (s : Level G D l)

def Panels.ends (e : Sides G D) := edge (p.chart s).first (p.chart s).second e

theorem Panels.read_border (e : Sides G D) :
    s((p.ends s e).1.val, (p.ends s e).2.val) =
      p.border (twist (p.direct l) e) := by
  unfold Panels.ends
  have same := reverse_edge (a := p.one) (b := p.two) e
  change _ = s((edge p.one p.two _).1,(edge p.one p.two _).2)
  cases q : p.direct l e.1
  · rw [show twist (p.direct l) e = reverseSide e from ite_eq_right (by simp [q]),same]
    simpa only [edge,Panels.chart,q,Bool.false_eq_true,ite_false,
      Prod.fst_swap,Prod.snd_swap] using
      (Sym2.eq_swap (a := (edge p.two p.one e).1) (b := (edge p.two p.one e).2))
  simp [twist,edge,Panels.chart,q]

theorem Panels.read_ends (e f : Sides G D)
    (eq : p.border (twist (p.direct l) e) = p.border (twist (p.direct l) f)) :
    p.ends s e = p.ends s f := by
  rw [← p.read_border s,← p.read_border s] at eq
  rcases Sym2.eq_iff.mp eq with ⟨u,v⟩|⟨u,_⟩
  · exact Prod.ext (Subtype.ext u) (Subtype.ext v)
  exact (zero_ne_one (α := F2) ((p.ends s e).1.property.2.symm.trans
    ((congrArg l u).trans (p.ends s f).2.property.2))).elim

theorem Panels.paired (link : ∀ x, Link G x) (cov : Covered G D) :
    Paired (p.chart s).first (p.chart s).second := by
  choose f hf hu using p.other link cov
  have twice (e) : f (f e) = e := (hu (f e) e ⟨(hf e).1.symm,(hf e).2.symm⟩).symm
  let g := twist (p.direct l)
  have inv : Function.Involutive g := twist_back _
  refine ⟨fun e => g (f (g e)),fun e => ⟨?_,?_,?_⟩⟩
  · dsimp only
    rw [inv _,twice,inv _]
  · intro eq
    exact (hf (g e)).1 ((inv _).symm.trans (congrArg g eq))
  apply p.read_ends s
  change p.border (g (g (f (g e)))) = p.border (g e)
  rw [inv _]
  exact (hf _).2.symm

end
end FourColor.HexTurn.Net
