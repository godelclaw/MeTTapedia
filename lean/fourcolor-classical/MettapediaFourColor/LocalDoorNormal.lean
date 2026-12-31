import MettapediaFourColor.LocalDoorMoves

/-!
# Normalising a locked diamond

When the endpoints agree, the two middle rim vertices have distinct
colours. Call these 2 and 1, with 0 for the endpoints. Vertices 8
and 9 then have colours 0 and 3. By reflection it suffices to take
8 to have colour 0. This forces the lower rim, leaving three possibilities
on the upper rim.
-/
namespace FourColor.Augment.Local.Port.Door
open SimpleGraph
set_option backward.isDefEq.respectTransparency false
variable {A B A' B' : Type} {D : Panel A} {E : Panel B} {w z : Field A B} {k : ℕ}
def Normal (p : Stem) :=
  p 0 = 0 ∧ p 1 = 0 ∧ p 3 = 2 ∧ p 6 = 1 ∧
  p 8 = 0 ∧ p 9 = 3 ∧ p 4 = 1 ∧ p 7 = 2 ∧
  ((p 2 = 1 ∧ p 5 = 2) ∨ (p 2 = 1 ∧ p 5 = 3) ∨ (p 2 = 3 ∧ p 5 = 2))

private theorem missing (x l a b s : C) (xl : x ≠ l) (xa : x ≠ a) (xb : x ≠ b)
    (la : l ≠ a) (lb : l ≠ b) (ab : a ≠ b) (sl : s ≠ l) (sa : s ≠ a) (sb : s ≠ b) :
    s = x := by unfold C at *; omega

theorem Core.triple {p : Stem} (h : Core p) (e : p 0 = p 1) :
    p 0 ≠ p 3 ∧ p 0 ≠ p 6 ∧ p 3 ≠ p 6 := by
  obtain ⟨a,l,d,b,r,g,u,v,m,n,z,t,y,k,h₁,i,h₂,j,w,h₃,f⟩ := h
  rw [← e] at b r g
  refine ⟨l,r,fun c => ?_⟩
  rw [← c] at m n
  exact y ((missing _ _ _ _ _ l a b u.symm m.symm z h₁ k i).trans
    (missing _ _ _ _ _ l d g v n t j w f).symm)

def frame (x l r : C) : Perm :=
  let α : Perm := Equiv.swap x 0
  let β := α.trans (Equiv.swap (α l) 2)
  β.trans (Equiv.swap (β r) 1)

theorem frame_spec (x l r : C) (h : x ≠ l ∧ x ≠ r ∧ l ≠ r) :
    let σ := frame x l r
    σ x = 0 ∧ σ l = 2 ∧ σ r = 1 := by revert x l r; decide

private theorem rim {a b : C} (ha : 0 ≠ a) (la : a ≠ 2) (hb : 0 ≠ b)
    (rb : b ≠ 1) (ab : a ≠ b) :
    (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 2) := by
  unfold C at *
  omega

theorem Core.normal {p : Stem} (h : Core p)
    (x : p 0 = 0) (y : p 1 = 0) (l : p 3 = 2) (r : p 6 = 1)
    (s : p 8 = 0) (t : p 9 = 3) : Normal p := by
  obtain ⟨a,_,d,b,_,g,u,v,m,n,z,_,_,_,_,_,_,_,w,_,f⟩ := h
  rw [x] at a d
  rw [y] at b g
  rw [l] at u v
  rw [r] at m n
  rw [t] at w f
  refine ⟨x,y,l,r,s,t,?_,?_,rim a u b m z⟩ <;> unfold C at * <;> omega

theorem orient (h : Valid D E w) (x : w.stem 0 = 0) (y : w.stem 1 = 0)
    (l : w.stem 3 = 2) (r : w.stem 6 = 1) :
    Normal w.stem ∨ Normal w.mirror.stem := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,a,_,b,_,c,d,_,e,_⟩ := h.1
  rw [l] at b d
  rw [r] at c e
  have cases : w.stem 8 = 0 ∧ w.stem 9 = 3 ∨ w.stem 9 = 0 ∧ w.stem 8 = 3 := by
    unfold C at *
    omega
  rcases cases with ⟨s,t⟩|⟨s,t⟩
  · exact .inl (h.1.normal x y l r s t)
  exact .inr (h.mirror.1.normal x y l r s t)

theorem normalise (d : Stable D) (e : Stable E) (h : Valid D E w) (a : Closed w) :
    ∃ σ, Normal (w.paint σ).stem ∨ Normal (w.paint σ).mirror.stem := by
  obtain ⟨x,l,r⟩ := frame_spec _ _ _ (h.1.triple a)
  let σ := frame (w.stem 0) (w.stem 3) (w.stem 6)
  exact ⟨σ,orient (h.paint d e σ) x ((congrArg σ (Eq.symm a)).trans x) l r⟩

end FourColor.Augment.Local.Port.Door
