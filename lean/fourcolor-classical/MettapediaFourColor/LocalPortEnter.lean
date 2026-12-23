import MettapediaFourColor.LocalPortInstall

/-!
# An equal cut is sufficient for a repair

On an even ring, one nonzero difference on the cut means exactly
two alternating boundary colours. A translation and a transposition
name them 0 and 1. Both renamings can be made by whole components.
An initial opening anywhere strictly inside the patch suffices.
-/

namespace FourColor.Augment.Local.Port.Dual.Crown
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord

def name (a x : Ink) := if a = 0 then x else exchangeInk a x

private theorem paint {W : Type} [Finite W] {H : SimpleGraph W} {p : W → Ink}
    (ok : Vertex.Proper H p) (a c : Ink) :
    Vertex.Route H p (fun v => name a (p v + c)) := by
  have t : Vertex.Route H p (fun v => p v + c) := by
    by_cases h : c = 0
    · simp only [h,add_zero]
      exact .refl
    exact Vertex.translate ok h (fun _ => .inr rfl)
      (fun {_ _} _ => (show ∀ x y c : Ink, x+y = c ↔ x+c+(y+c) = c by decide +kernel) _ _ _)
  by_cases z : a = 0
  · simpa only [name,ite_eq_left z] using t
  apply t.trans
  apply Vertex.translate (Vertex.route_proper ok t) z
  · intro i
    exact (show ∀ x a : Ink, x = name a x ∨ x+a = name a x by decide +kernel) _ _
  intro i j _
  exact (show ∀ x y a : Ink, x+y = a ↔ name a x+name a y = a by decide +kernel) _ _ _

theorem equal_cut {w : Word 10} {a : Ink} (nz : a ≠ 0)
    (same : ∀ i, w i + w (i + 1) = a) : Reaches Filled w := by
  intro W _ H z ring p ok h
  subst w
  let c := p (z 0)
  let q (v) := name (a+(0,1)) (p v + c)
  have t : Vertex.Route H p q := paint ok _ _
  have init : q (z 0) = 0 :=
    (show ∀ a x : Ink, name (a+(0,1)) (x+x) = 0 by decide +kernel) a c
  have nxt (i : Fin 10) : q (z (i+1)) = q (z i) + (0,1) :=
    (show ∀ a x y c : Ink, a ≠ 0 → x+y = a →
      name (a+(0,1)) (y+c) = name (a+(0,1)) (x+c) + (0,1)
      by decide +kernel) _ _ _ _ nz (same i)
  have eq : q ∘ z = row 0101010101 := by
    funext j
    induction j using Fin.induction with
    | zero => exact init
    | succ i ih =>
      have step : i.succ = (i.castSucc : Fin 10) + 1 :=
        (show ∀ j : Fin 9, j.succ = j.castSucc + 1 by decide +kernel) i
      change q (z i.succ) = _
      rw [step,nxt,show q (z i.castSucc) = _ from ih]
      exact (show ∀ j : Fin 10, row 0101010101 j + (0,1) = row 0101010101 (j+1)
        by decide +kernel) _
  obtain ⟨r,s,e⟩ := alternating ring q (Vertex.route_proper ok t) eq
  exact ⟨r,t.trans s,e⟩

theorem no_direct : ¬Filled (row 0101010101) := by
  rintro ⟨u,x,e⟩
  have alt (i : Fin 5) : x (i+1) = x i + (0,1) := by
    obtain ⟨_,ne,_,a,b⟩ := e i
    obtain ⟨_,_,_,c,d⟩ := e (i+1)
    exact (show ∀ i : Fin 5, ∀ s t : Ink, s ≠ t → s ≠ row 0101010101 (middle i) →
      s ≠ row 0101010101 (middle i + 1) → t ≠ row 0101010101 (middle (i+1)) →
      t ≠ row 0101010101 (middle (i+1) + 1) → t = s + (0,1) by decide +kernel)
      i _ _ ne a b c d
  have twice (i : Fin 5) : x (i+1+1) = x i := by
    rw [alt,alt]
    exact (show ∀ a : Ink, a+(0,1)+(0,1) = a by decide +kernel) _
  have back : x 4 = x 0 := (twice 2).trans (twice 0)
  exact (e 4).2.1 back

end FourColor.Augment.Local.Port.Dual.Crown
