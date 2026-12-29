import MettapediaFourColor.LocalPortFreezeLower

/-!
# Recognizing an entire Kempe component from its changed sites
-/
namespace FourColor.Augment.Local.Port.Vertex.Freeze
open SimpleGraph Relation Equiv Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {a : Ink} {x y : W}

theorem follows (ok : Proper H q) (e : (chains H p a).Adj x y)
    (changed : q x = p x + a) : p y ≠ q y := by
  intro f
  apply ok e.1
  rw [changed,← f]
  exact (show ∀ i j k : Ink, i + j = k → i + k = j by decide +kernel) _ _ _ e.2

/-- Connectivity of the indicated changes and properness of the
destination suffice. No independent guess of the far boundary is needed. -/
theorem whole (ok : Proper H q) (root : p x ≠ q x)
    (link : ∀ i, p i ≠ q i → (chains H p a).Reachable x i ∧ q i = p i + a) :
    q = flip H p a x := by
  have stay (i) (d : (chains H p a).Reachable x i) : p i ≠ q i := by
    rw [reachable_iff_reflTransGen] at d
    induction d with
    | refl => exact root
    | tail _ e ih => exact follows ok e (link _ ih).2
  funext i
  rw [flip]
  split
  · next d => exact (link _ (stay _ d)).2
  next n => exact (Classical.byContradiction fun t => n (link _ (Ne.symm t)).1)

theorem one_move (ok : Proper H q) (nz : a ≠ 0) (root : p x ≠ q x)
    (link : ∀ i, p i ≠ q i → (chains H p a).Reachable x i ∧ q i = p i + a) :
    Step H p q := ⟨a,nz,x,whole ok root link⟩

/-- Count a move by its actual support. -/
def Pick (H : SimpleGraph W) (n : ℕ) (p q : W → Ink) := Step H p q ∧ Budget H n p q

theorem single (ok : Proper H q) (diff : p x ≠ q x)
    (small : ∀ i, p i ≠ q i → i = x) : Pick H 1 p q := by
  classical
  refine ⟨one_move ok (a := p x + q x) ?_ diff ?_,ok,{x},by simp,?_⟩
  · exact (show ∀ b c : Ink, b ≠ c → b + c ≠ 0 by decide +kernel) _ _ diff
  · intro j f
    rw [small _ f]
    exact ⟨.rfl,(show ∀ b c : Ink, c = b + (b + c) by decide +kernel) _ _⟩
  exact fun _ d => Finset.mem_singleton.mpr (small _ d)

theorem widen {n m : ℕ} (u : Pick H n p q) (e : n ≤ m) : Pick H m p q :=
  ⟨u.1,u.2.1,by
    obtain ⟨S,le,b⟩ := u.2.2
    exact ⟨S,le.trans e,b⟩⟩

end
end FourColor.Augment.Local.Port.Vertex.Freeze
