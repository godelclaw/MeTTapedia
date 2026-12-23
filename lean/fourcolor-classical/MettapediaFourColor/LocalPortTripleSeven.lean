import MettapediaFourColor.LocalPortTripleBudget

/-!
# Sending an alternative hub colour to one of two spokes

The other four neighbours of the hub form a path from z₁ through
v,s to z₆. An alternative for the three fives either completes the
colouring or agrees with exactly one of v,s. In the latter case the
old hub colour is determined uniquely by this four-vertex path.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Triple
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Triangle.Frame (write writes restore)
variable {W : Type} {G : SimpleGraph W} {p q : W → Ink} {x y u v s : W}
  {z : Fin 7 → W} {P : (W → Ink) → Prop}
open Triple.Frame (ticket)

abbrev common (G : SimpleGraph W) (x y u h : W) :=
  erase G (fun i => Triangle.inside x y u i ∨ i = h)

structure Seven (G : SimpleGraph W) (x y u : W) (z : Fin 7 → W) (v s : W) : Prop
    extends Frame G x y u z where
  dist : Function.Injective z
  farV : ¬Triangle.inside x y u v
  farS : ¬Triangle.inside x y u s
  uv : G.Adj (z 1) v
  vs : G.Adj v s
  sz : G.Adj s (z 6)
  hub : ∀ i, G.Adj (z 0) i ↔ i = x ∨ i = y ∨ i = u ∨ i = z 1 ∨ i = v ∨ i = s ∨ i = z 6

namespace Seven
variable {h : Ink} (f : Seven G x y u z v s)
include f

theorem hs : G.Adj (z 0) s := (f.hub s).mpr (by simp)
theorem hv : G.Adj (z 0) v := (f.hub v).mpr (by simp)

theorem legal (e : ticket P G x y u z p h) :
    p (z 0) ≠ p (z 1) ∧ p (z 0) ≠ p v ∧ p (z 0) ≠ p s ∧ p (z 0) ≠ p (z 6) :=
  ⟨e.1 ⟨f.far _,f.far _,(f.hub _).mpr (by simp)⟩,
    e.1 ⟨f.far _,f.farV,f.hv⟩,e.1 ⟨f.far _,f.farS,f.hs⟩,
    e.1 ⟨f.far _,f.far _,(f.hub _).mpr (by simp)⟩⟩

theorem unaffected (e : ticket P G x y u z p h) :
    Vertex.Proper (erase G (· = z 0)) p := by
  obtain ⟨⟨a,b,c⟩,⟨d,k,l⟩,r,m,n,t⟩ := e.2.2.1
  have check {i j} (hi : Triangle.inside x y u i) (edge : G.Adj i j)
      (ne : j ≠ z 0) : p i ≠ p j := by
    rcases hi with rfl|rfl|rfl
    · rcases (f.start _).mp edge with rfl|rfl|rfl|rfl|rfl
      exacts [d.symm,False.elim (ne rfl),a,b,c]
    · rcases (f.mid _).mp edge with rfl|rfl|rfl|rfl|rfl
      exacts [d,r.symm,False.elim (ne rfl),k,l]
    rcases (f.stop _).mp edge with rfl|rfl|rfl|rfl|rfl
    exacts [r,False.elim (ne rfl),m,n,t]
  intro i j g
  by_cases a : Triangle.inside x y u i
  · exact check a g.2.2 g.2.1
  by_cases b : Triangle.inside x y u j
  · exact (check b g.2.2.symm g.1).symm
  exact e.1 ⟨a,b,g.2.2⟩

theorem offer [DecidableEq W] (st : Stable (common G x y u (z 0)) P)
    (no : ∀ p, P p → ¬Vertex.Proper G p) (e : ticket P G x y u z p h) :
    let q := Function.update p (z 0) h
    P q ∧ (Defect G (z 0) v q ∨ Defect G (z 0) s q) := by
  let q := Function.update p (z 0) h
  have proper := f.unaffected e
  have keep : P q := (st.edit (p := p) (fun _ _ g =>
    proper ⟨fun a => g.1 (.inr a),fun a => g.2.1 (.inr a),g.2.2⟩) (.inr rfl) h).mpr e.2.1
  have hit {j} (adj : G.Adj (z 0) j) (eq : q (z 0) = q j) : j = v ∨ j = s := by
    rw [show q (z 0) = h from Function.update_self _ _ _,
      show q j = p j from Function.update_of_ne adj.symm.ne _ _] at eq
    obtain ⟨l,r,a,b,c⟩ := e.2.2.2
    rcases (f.hub j).mp adj with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    exacts [False.elim (a eq),False.elim (b eq),False.elim (c eq),
      False.elim (l eq),.inl rfl,.inr rfl,False.elim (r eq)]
  have events {i j} (g : G.Adj i j) (eq : q i = q j) :
      (i = z 0 ∧ (j = v ∨ j = s)) ∨ (j = z 0 ∧ (i = v ∨ i = s)) := by
    by_cases a : i = z 0
    · subst i; exact .inl ⟨rfl,hit g eq⟩
    by_cases b : j = z 0
    · subst j; exact .inr ⟨rfl,hit g.symm eq.symm⟩
    simp only [q,Function.update_of_ne a,Function.update_of_ne b] at eq
    exact False.elim (proper ⟨a,b,g⟩ eq)
  have different : q v ≠ q s := by
    simp only [q,Function.update_of_ne f.hv.symm.ne,Function.update_of_ne f.hs.symm.ne]
    exact e.1 ⟨f.farV,f.farS,f.vs⟩
  have only (t : W) (eq : q (z 0) = q t) (side : t = v ∨ t = s) :
      Defect G (z 0) t q := by
    have force (j) (pos : j = v ∨ j = s) (same : q (z 0) = q j) : j = t := by
      rcases pos with rfl|rfl <;> rcases side with rfl|rfl
      exacts [rfl,False.elim (different (same.symm.trans eq)),
        False.elim (different (eq.symm.trans same)),rfl]
    refine ⟨eq,?_⟩
    intro i j g a
    rcases events g a with ⟨rfl,b⟩|⟨rfl,b⟩
    · exact .inl ⟨rfl,force _ b a⟩
    exact .inr ⟨force _ b a.symm,rfl⟩
  refine ⟨keep,?_⟩
  by_cases a : q (z 0) = q v
  · exact .inl (only _ a (.inl rfl))
  by_cases b : q (z 0) = q s
  · exact .inr (only _ b (.inr rfl))
  apply False.elim (no q keep ?_)
  intro i j g eq
  rcases events g eq with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩
  exacts [a eq,b eq,a eq.symm,b eq.symm]

end Seven
end
end FourColor.Augment.Local.Port.Dual.Moment.Triple
