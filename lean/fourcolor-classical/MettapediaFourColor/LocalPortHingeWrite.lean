import MettapediaFourColor.LocalPortHingeSides

/-!
# Changing one neighbour while preserving the opposite star

From an opening at h,v one switch can make u agree with w. A
second switch can give u any of the three admissible colours.
Both moves leave w and every neighbour of w unchanged.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Hinge
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {W : Type} {G : SimpleGraph W} {h v u w y : W} {R : Data G}
  {p q : W → Ink} {a : Ink} {P : (W → Ink) → Prop}
local notation "H" => erase G (· = h)

abbrev mark (P : (W → Ink) → Prop) (G : SimpleGraph W) (h v : W) (p : W → Ink) :=
  Defect G h v p ∧ P p

def paint (G : SimpleGraph W) (h u : W) (p : W → Ink) (a : Ink) :=
  Vertex.flip (erase G (· = h)) p (p u + a) u

theorem painted : paint G h u p a u = a := by
  simp only [paint,Vertex.flip,ite_eq_left Reachable.rfl]
  exact (show ∀ x y : Ink, x + (x+y) = y by decide +kernel) _ _

theorem legal : Vertex.Route H p (paint G h u p a) := by
  by_cases e : p u + a = 0
  · have eq : paint G h u p a = p := by
      funext i
      simp only [paint,Vertex.flip,e,add_zero,ite_self]
    rw [eq]
    exact .refl
  exact .single ⟨_,e,u,rfl⟩

theorem undo (ok : Vertex.Proper H p) :
    paint G h u (paint G h u p a) (p u) = p := by
  rw [paint,painted,add_comm a]
  funext j
  simp only [paint,Vertex.flip,chains_eq ok]
  split
  · exact (show ∀ x d : Ink, x+d+d = x by decide +kernel) _ _
  rfl

abbrev Agrees (G : SimpleGraph W) (w : W) (p q : W → Ink) :=
  ∀ y, y = w ∨ G.Adj w y → q y = p y

variable (b : Sides R h v u w) (st : Stable (erase G (· = h)) P)
  (no : ∀ q, P q → ¬Vertex.Proper G q)
include b st no

theorem write (e : mark P G h v p) (target : a ≠ p v) (via : p w = p u ∨ p w = a) :
    mark P G h v (paint G h u p a) ∧ Agrees G w p (paint G h u p a) := by
  let d := p u + a
  let q := paint G h u p a
  by_cases nz : d = 0
  · have same : q = p := by
      funext i
      change (if (Vertex.chains H p d).Reachable u i then p i + d else p i) = _
      simp [nz]
    rw [show paint G h u p a = p from same]
    exact ⟨e,fun _ _ => rfl⟩
  have ok : Vertex.Proper H p := e.1.outside rfl (fun _ _ => rfl)
  have diff : p u ≠ p v := ok ⟨b.left.symm.ne,b.mid.symm.ne,b.before.symm⟩
  have bits : bit d (p u) ≠ bit d (p v) :=
    (show ∀ x y z : Ink, x + y ≠ 0 → x ≠ z → y ≠ z → bit (x+y) x ≠ bit (x+y) z
      by decide +kernel) _ _ _ nz diff target
  have off : ¬(Vertex.chains H p d).Reachable u w := b.separate st no e.1 e.2 nz bits
  have hue {j} (r : (Vertex.chains H p d).Reachable u j) : p j = p u ∨ p j = a := by
    have := Vertex.two_colours r
    rwa [show p u + d = a from (show ∀ x y : Ink, x+(x+y) = y by decide +kernel) _ _] at this
  have keep {j} (eq : p j = p v) : q j = p v := by
    have away : ¬(Vertex.chains H p d).Reachable u j := fun r =>
      (hue r).elim (fun k => diff (k.symm.trans eq)) (fun k => target (k.symm.trans eq))
    exact (ite_eq_right away).trans eq
  have same : Agrees G w p q := by
    rintro j (rfl|adj)
    · exact ite_eq_right off
    by_cases atH : j = h
    · subst j
      exact (keep e.1.1).trans e.1.1.symm
    apply ite_eq_right
    intro reach
    have link : (H).Adj w j := ⟨b.right.symm.ne,atH,adj⟩
    have pair : p w + p j = d := by
      rcases via with g|g <;> rcases hue reach with r|r
      · exact (ok link (g.trans r.symm)).elim
      · rw [g,r]
      · rw [g,r,add_comm]
      exact (ok link (g.trans r.symm)).elim
    exact off (reach.trans (show (Vertex.chains H p d).Adj w j from ⟨link,pair⟩).symm.reachable)
  have back {j} (eq : q j = p v) : p j = p v := by
    by_cases r : (Vertex.chains H p d).Reachable u j
    · have hq : q j = p j + d := ite_eq_left r
      rw [hq] at eq
      rcases hue r with l|l
      · rw [l,show p u + d = a from (show ∀ x y : Ink, x+(x+y) = y by decide +kernel) _ _] at eq
        exact (target eq).elim
      rw [l,show a + d = p u from (show ∀ x y : Ink, y+(x+y) = x by decide +kernel) _ _] at eq
      exact (diff eq).elim
    exact (show p j = q j from (ite_eq_right r).symm).trans eq
  refine ⟨⟨⟨(keep e.1.1).trans (keep (j := v) rfl).symm,?_⟩,(st ok legal).mpr e.2⟩,same⟩
  intro i j adj eq
  by_cases l : i = h
  · subst i
    exact e.1.2 adj (e.1.1.trans (back (eq.symm.trans (keep e.1.1))).symm)
  by_cases r : j = h
  · subst j
    exact e.1.2 adj ((back (eq.trans (keep e.1.1))).trans e.1.1.symm)
  exact (Vertex.route_proper ok legal ⟨l,r,adj⟩ eq).elim

end
end FourColor.Augment.Local.Port.Dual.Moment.Hinge
