import MettapediaFourColor.LocalPortBlinkBeats
import MettapediaFourColor.LocalPortReverse

/-!
# Keeping an entire colour class fixed through three rim patterns
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally.Ribbon
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Binary.Restore Blink
variable {W : Type} {G : SimpleGraph W} {x y i j u v r s t : W} {p q l : W → Ink}
  {a b c d k : Ink} {z : Fin 5 → W} {n : ℕ}

/-- Steps preserve the *whole* set of sites named k. The hub is isolated. -/
inductive Holding (G : SimpleGraph W) (x : W) (k : Ink) (p : W → Ink) : ℕ → (W → Ink) → Prop
  | stay {n : ℕ} : Holding G x k p n p
  | more {n : ℕ} {q l : W → Ink} : Holding G x k p n q → Vertex.Step (holeAt G x) q l →
      (∀ i, l i = k ↔ q i = k) → Holding G x k p (n+1) l

theorem Holding.fixed (r : Holding G x k p n q) (i : W) : q i = k ↔ p i = k := by
  induction r with
  | stay => rfl
  | more _ _ e ih => exact (e i).trans ih

theorem Holding.route (r : Holding G x k p n q) : Vertex.Route (holeAt G x) p q := by
  induction r with
  | stay => exact .refl
  | more _ h _ ih => exact .tail ih h

theorem Holding.wait (r : Holding G x k p n q) : Holding G x k p (n+1) q := by
  induction r with
  | stay => exact .stay
  | more _ h e ih => exact .more ih h e

theorem Holding.ok (r : Holding G x k p n q) (ok : Vertex.Proper (holeAt G x) p) :
    Vertex.Proper (holeAt G x) q := Vertex.route_proper ok r.route

def back (z : Fin 5 → W) (i : Fin 5) : Fin 5 → W := fun j => z (i + -j)

theorem backwards (r : Ring G x z) (i : Fin 5) : Ring G x (back z i) where
  center _ := r.center _
  rim j := by
    have e : i + -(j+1) + 1 = i + -j := by abel
    unfold back
    rw [← e]
    exact (r.rim _).symm
  full w h := by
    obtain ⟨j,rfl⟩ := r.full _ h
    exact ⟨i-j,congrArg z (by abel : i + -(i-j) = j)⟩

theorem cuts_back (d : Disk G x z) (i : Fin 5) : Divides (holeAt G x) (back z i) :=
  PlanarCuts.reverse_divides (d.cuts i)

/-- Read from the neighbour which has the fixed colour k. -/
def Middle (z : Fin 5 → W) (p : W → Ink) := p (z 1) = p (z 4)
def Left (z : Fin 5 → W) (p : W → Ink) := p (z 1) = p (z 3)
def Right (z : Fin 5 → W) (p : W → Ink) := p (z 2) = p (z 4)

theorem option (d : Ring G x z) (ok : Vertex.Proper (holeAt G x) p)
    (one : ∀ i : Fin 5, p (z i) = p (z 0) → i = 0) :
    Middle z p ∨ Left z p ∨ Right z p := by
  obtain ⟨j,e⟩ := doubles d ok
  fin_cases j
  · exact (absurd (one 2 e.symm) (by decide))
  · exact .inr (.inl e)
  · exact .inr (.inr e)
  · exact (absurd (one 3 e) (by decide))
  · exact .inl e.symm

theorem extra (h : Finish G x n p) : Finish G x (n+1) p := by
  induction h with
  | ready t => exact .ready t
  | more e _ ih => exact .more e ih

theorem to_middle (d : Disk G x z) (ok : Vertex.Proper (holeAt G x) p)
    (one : ∀ i : Fin 5, p (z i) = p (z 0) → i = 0) (no : ¬ Finish G x (n+1) p) :
    ∃ q, Holding G x (p (z 0)) p 1 q ∧ Middle z q ∧ ¬ Finish G x n q := by
  rcases option d.toRing ok one with e|e|e
  · refine ⟨p,.stay,e,fun h => no ?_⟩
    exact extra h
  · have m := four_names (d.toRing.start 1) no
      (show p (start z 1 0) = p (start z 1 2) from e)
    rcases forward (d.toRing.start 1) (d.cuts 1) ok m with ⟨_,h,_,t⟩|⟨h,f⟩
    · exact (no (.more h (.ready t))).elim
    exact ⟨_,.more .stay h (fun _ => holds m.ad.symm m.cd.symm),
      f.second.trans f.first.symm,fun j => no (.more h j)⟩
  have m := four_names (backwards d.toRing 4) no (show p (back z 4 0) = p (back z 4 2) from e.symm)
  rcases forward (backwards d.toRing 4) (cuts_back d 4) ok m with ⟨_,h,_,t⟩|⟨h,f⟩
  · exact (no (.more h (.ready t))).elim
  exact ⟨_,.more .stay h (fun _ => holds m.ad.symm m.cd.symm),
    f.first.trans f.second.symm,fun j => no (.more h j)⟩

structure Three (G : SimpleGraph W) (x : W) (z : Fin 5 → W) (p q l r : W → Ink) : Prop where
  center : Holding G x (p (z 0)) p 2 q
  first : Holding G x (p (z 0)) p 2 l
  last : Holding G x (p (z 0)) p 2 r
  middle : Middle z q
  left : Left z l
  right : Right z r
  keepLeft : ∀ i, i ≠ (1 : Fin 5) → l (z i) = q (z i)
  keepRight : ∀ i, i ≠ (4 : Fin 5) → r (z i) = q (z i)

theorem supply (d : Disk G x z) (ok : Vertex.Proper (holeAt G x) p)
    (one : ∀ i : Fin 5, p (z i) = p (z 0) → i = 0) (no : ¬ Finish G x 2 p) :
    ∃ q l r, Three G x z p q l r := by
  obtain ⟨q,w,e,no⟩ := to_middle (n := 1) d ok one no
  have eq := (w.fixed (z 0)).mpr rfl
  have f := four_names (d.toRing.start 4) no
    (show q (start z 4 0) = q (start z 4 2) from e.symm)
  have g := four_names (backwards d.toRing 1) no
    (show q (back z 1 0) = q (back z 1 2) from e)
  rcases forward (d.toRing.start 4) (d.cuts 4) (w.ok ok) f with ⟨_,h,_,t⟩|⟨h,v⟩
  · exact (no (.more h (.ready t))).elim
  rcases forward (backwards d.toRing 1) (cuts_back d 1) (w.ok ok) g with ⟨_,j,_,t⟩|⟨j,u⟩
  · exact (no (.more j (.ready t))).elim
  rw [← eq] at w
  refine ⟨q,_,_,?_,?_,?_,e,u.second.trans u.first.symm,v.first.trans v.second.symm,?_,?_⟩
  · rw [← eq]; exact w.wait
  · rw [← eq]; exact .more w j (fun _ => holds g.ab.symm g.bc)
  · rw [← eq]; exact .more w h (fun _ => holds f.ab.symm f.bc)
  · intro i ne
    fin_cases i
    · exact u.left
    · exact (ne rfl).elim
    · exact u.gap
    · exact u.first
    · exact u.right.trans e
  intro i ne
  fin_cases i
  · exact v.left
  · exact v.right.trans e.symm
  · exact v.first
  · exact v.gap
  exact (ne rfl).elim

end
end FourColor.Augment.Local.Port.Vertex.Tally.Ribbon
