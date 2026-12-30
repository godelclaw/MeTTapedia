import MettapediaFourColor.LocalPortBlinkFlank
import MettapediaFourColor.LocalPortMomentEscape

/-!
# Moving the hole from a six to a pair of fives
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally.Blink
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Binary.Restore
variable {W : Type} {G : SimpleGraph W} {x y u v : W} {p q : W → Ink}
  {a b c d t : Ink} {z : Fin 5 → W} {S : Finset (W → Ink)} {i : Fin 5}
variable {n : ℕ} {r : W → Ink}
variable {w : Fin 5 → W}
open Port.Dual.Moment
variable [G.LocallyFinite] {R : Data G} {h : W} {b6 : Fin 6 → W}
open RimWord Triangle
variable {v7 : Fin 7 → W} {P : (W → Ink) → Prop}

variable [Finite W]

omit [Finite W] in
theorem smaller (G : SimpleGraph W) (x y h : W) :
    erase G (Moment.Triangle.inside x y h) ≤ away2 G x y := by
  intro i j e
  exact ⟨fun a => e.1 (.inl a),fun a => e.2.1 (.inl a),fun a => e.1 (.inr (.inl a)),
    fun a => e.2.1 (.inr (.inl a)),e.2.2⟩

omit [G.LocallyFinite] in
theorem alt_pair (f : Moment.Triangle.Rows R x y h v7)
    (st : Stable (erase G (Moment.Triangle.inside x y h)) P) (no : ∀ q, P q → ¬ Vertex.Proper G q)
    (hp : P p) (ok : Vertex.Proper (holeAt G h) p)
    (l : p (v7 4) = p (v7 6)) (m : p (v7 5) = p (v7 0)) :
    ∃ q, P q ∧ Defect G x y q ∧ q (v7 6) ≠ q x ∧ q (v7 5) ≠ q x := by
  classical
  have xs := st.larger (Moment.Triangle.alone (G := G)
    (show Moment.Triangle.inside x y h x from .inl rfl))
  have ys := st.larger (Moment.Triangle.alone (G := G)
    (show Moment.Triangle.inside x y h y from .inr (.inl rfl)))
  have hs := st.larger (Moment.Triangle.alone (G := G)
    (show Moment.Triangle.inside x y h h from .inr (.inr rfl)))
  have col : Names (p x) (p y) (p (v7 4)) (p (v7 5)) :=
    distinct_four (f.c.full hs no hp ok) l m
  have X : x ≠ h := (f.c.spoke 0).symm.ne
  have Y : y ≠ h := (f.c.spoke 1).symm.ne
  have F (j : Fin 7) : v7 j ≠ h := fun a => f.far j (.inr (.inr a))
  have A : p x ≠ p (v7 2) := ok ⟨X,F 2,f.a.spoke 4⟩
  have B : p y ≠ p (v7 2) := ok ⟨Y,F 2,f.b'.spoke 2⟩
  have pin (g : W) (e : g = x ∨ g = y) (a : Ink) (b : Ink) :
      Function.update (Function.update p h a) g b (v7 6) = p (v7 4) ∧
      Function.update (Function.update p h a) g b (v7 5) = p (v7 5) := by
    have ne (j) : v7 j ≠ g := fun d =>
      f.far j (e.elim (fun t => .inl (d.trans t)) (fun t => .inr (.inl (d.trans t))))
    simp only [Function.update_of_ne (ne _),Function.update_of_ne (F _),l,and_self]
  rcases ((col.cover (p (v7 2))).resolve_left A.symm).resolve_left B.symm with j|j
  · -- The shared tip has the colour of the first alternating site.
    let r := Function.update p h (p y)
    have hy : Defect G h y r := by
      apply (f.c.replace p 1 (p y)).mpr
      refine ⟨ok,?_,rfl⟩
      intro i e
      fin_cases i
      exacts [(col.ab e).elim,rfl,(col.bc.symm e).elim,(col.bd.symm e).elim,
        (col.bc.symm (l.trans e)).elim,(col.bd.symm (m.trans e)).elim]
    have hr : P r := (hs.edit ok (u := h) rfl _).mpr hp
    have oy : Vertex.Proper (holeAt G y) r := (faulty hy).right
    have full := f.b'.full ys no hr oy
    have single : ∀ i, r (Moment.Triangle.second h x v7 i) = r x → i = 1 := by
      apply lone full 1 0 2 4 _ _ _ 3 (by decide)
      · change r x ≠ r h
        simpa only [r,Function.update_of_ne X,Function.update_self] using col.ab
      · change r x ≠ r (v7 2)
        simpa only [r,Function.update_of_ne X,Function.update_of_ne (F 2)] using A
      · change r (v7 2) = r (v7 4)
        simpa only [r,Function.update_of_ne (F _)] using j
    let q := Function.update r y (p x)
    have d : Defect G y x q := (f.b'.replace r 1 (p x)).mpr
      ⟨oy,single,(Function.update_of_ne X _ _).symm⟩
    have eq : q x = p x := d.1.symm.trans (Function.update_self _ _ _)
    obtain ⟨e,k⟩ := pin y (.inr rfl) (p y) (p x)
    exact ⟨q,(ys.edit oy (u := y) rfl _).mpr hr,⟨d.1.symm,fun _ _ a b => (d.2 a b).symm⟩,
      fun a => col.ac.symm (e.symm.trans (a.trans eq)),
      fun a => col.ad.symm (k.symm.trans (a.trans eq))⟩
  · -- The shared tip has the colour of the last alternating site.
    let r := Function.update p h (p x)
    have hx : Defect G h x r := by
      apply (f.c.replace p 0 (p x)).mpr
      refine ⟨ok,?_,rfl⟩
      intro i e
      fin_cases i
      exacts [rfl,(col.ab.symm e).elim,(col.ac.symm e).elim,(col.ad.symm e).elim,
        (col.ac.symm (l.trans e)).elim,(col.ad.symm (m.trans e)).elim]
    have hr : P r := (hs.edit ok (u := h) rfl _).mpr hp
    have ox : Vertex.Proper (holeAt G x) r := (faulty hx).right
    have full := f.a.full xs no hr ox
    have single : ∀ i, r (Moment.Triangle.first y h v7 i) = r y → i = 0 := by
      apply lone full 0 1 4 2 _ _ _ 3 (by decide)
      · change r y ≠ r h
        simpa only [r,Function.update_of_ne Y,Function.update_self] using col.ab.symm
      · change r y ≠ r (v7 2)
        simpa only [r,Function.update_of_ne Y,Function.update_of_ne (F 2)] using B
      · change r (v7 2) = r (v7 0)
        simpa only [r,Function.update_of_ne (F _)] using j.trans m
    let q := Function.update r x (p y)
    have d : Defect G x y q := (f.a.replace r 0 (p y)).mpr
      ⟨ox,single,(Function.update_of_ne Y _ _).symm⟩
    have eq : q x = p y := Function.update_self _ _ _
    obtain ⟨e,k⟩ := pin x (.inl rfl) (p x) (p y)
    exact ⟨q,(xs.edit ox (u := x) rfl _).mpr hr,d,
      fun a => col.bc.symm (e.symm.trans (a.trans eq)),
      fun a => col.bd.symm (k.symm.trans (a.trans eq))⟩


end
end FourColor.Augment.Local.Port.Vertex.Tally.Blink
