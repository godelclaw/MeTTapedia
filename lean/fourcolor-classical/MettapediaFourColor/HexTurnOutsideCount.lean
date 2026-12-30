import MettapediaFourColor.HexTurnTied

/-!
# Counting outside darts with their two distinct incident triangles
-/
namespace FourColor.HexTurn.Net
open SimpleGraph Finset Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

variable {V : Type} {G : SimpleGraph V} {D : V → Prop} {l : V → F2}

variable (p : Panels G D) (s : Level G D l)

abbrev U (G : SimpleGraph V) (D : V → Prop) := {e : G.Dart // ¬ D e.fst ∧ ¬ D e.snd}

include s in
/-- Orient by the palette before choosing which of the two faces to use. -/
theorem Panels.ordered (link : ∀ x, Link G x) :
    ∃ (left right : Sides G D → V), ∀ e,
      ¬ D (left e) ∧ ¬ D (right e) ∧ l (left e) = 0 ∧ l (right e) = 1 ∧
      G.Adj (left e) (right e) ∧ G.Adj (left e) (p.site e) ∧
      G.Adj (right e) (p.site e) ∧ p.border e = s(left e,right e) := by
  let L (e) := if l (p.endOne e) = 0 then p.endOne e else p.endTwo e
  let R (e) := if l (p.endOne e) = 0 then p.endTwo e else p.endOne e
  refine ⟨L,R,fun e => ?_⟩
  obtain ⟨a,b,c⟩ := p.edges (fun x _ => link x) e
  obtain ⟨d,f⟩ := p.off e
  have neq := (f2_add_eq_one_iff_ne _ _).mp ((s c).trans (tick_out d f))
  have alt := (by decide : ∀ x y : F2, x ≠ y →
    (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)) _ _ neq
  rcases alt with ⟨i,j⟩|⟨i,j⟩
  · simp only [L,R,i,ite_true]
    exact ⟨d,f,trivial,j,c,a.symm,b.symm,rfl⟩
  simp only [L,R,i,one_ne_zero,ite_false]
  exact ⟨f,d,j,trivial,c.symm,b.symm,a.symm,Sym2.eq_swap⟩

include p s in
theorem Panels.outside (link : ∀ x, Link G x) : Nonempty (Sides G D ↪ U G D) := by
  classical
  obtain ⟨L,R,h⟩ := p.ordered s link
  let first (u v : V) (e : G.Adj u v) := (link u e).choose
  let stamp (e) := p.site e = first (L e) (R e) (h e).2.2.2.2.1
  let F (e : Sides G D) : G.Dart := ⟨(L e,R e),(h e).2.2.2.2.1⟩
  let put (e : Sides G D) : G.Dart := if stamp e then F e else (F e).symm
  have safe (e) : ¬ D (put e).fst ∧ ¬ D (put e).snd := by
    dsimp only [put]
    split
    · exact ⟨(h e).1,(h e).2.1⟩
    exact ⟨(h e).2.1,(h e).1⟩
  have canon {e f} (eq : put e = put f) : L e = L f ∧ R e = R f ∧ (stamp e ↔ stamp f) := by
    obtain ⟨_,_,a,b,_⟩ := h e
    obtain ⟨_,_,c,d,_⟩ := h f
    dsimp only [put] at eq
    split at eq <;> split at eq
    · exact ⟨congrArg (·.fst) eq,congrArg (·.snd) eq,by tauto⟩
    · exact (zero_ne_one (α := F2) (a.symm.trans
        ((congrArg l (show L e = R f from congrArg (·.fst) eq)).trans d))).elim
    · exact (zero_ne_one (α := F2) (c.symm.trans
        ((congrArg l (show L f = R e from congrArg (·.fst) eq.symm)).trans b))).elim
    exact ⟨congrArg (·.snd) eq,congrArg (·.fst) eq,by tauto⟩
  refine ⟨fun e => ⟨put e,safe e⟩,?_⟩
  intro e f eq
  obtain ⟨el,er,st⟩ := canon (congrArg Subtype.val eq)
  obtain ⟨_,_,_,_,a,b,c,d⟩ := h e
  obtain ⟨_,_,_,_,a',b',c',d'⟩ := h f
  apply p.border_inj (fun x _ => link x) _ (by rw [d,d',el,er])
  have same {u v u' v' : V} (uv : G.Adj u v) (uv' : G.Adj u' v')
      (x : u = u') (y : v = v') : first u v uv = first u' v' uv' := by
    subst u' v'
    rfl
  change p.site e = first _ _ a ↔ p.site f = first _ _ a' at st
  rw [← same a a' el er] at st
  rw [← el] at b'
  rw [← er] at c'
  obtain ⟨u,_,read⟩ := (link _ a).choose_spec
  have r := (read _).mp ⟨b,c⟩
  have t := (read _).mp ⟨b',c'⟩
  unfold first at st
  grind

end
end FourColor.HexTurn.Net
