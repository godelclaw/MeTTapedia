import MettapediaFourColor.StraightLocked

/-!
# The two lists at a five beside a six
-/
namespace FourColor.Augment.Local.Straight
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

open FourColor.Augment.Local.Port
attribute [local instance] Classical.propDecidable
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {V : Type} {H : SimpleGraph V} {p q : V → Ink} {d : Ink}

/-- The outside vertices in circuit order. The five sees u,v,z,w.
The six sees u,j,b,k,v. The two missing vertices see each other.
The exterior may have arbitrary further vertices and edges. -/
structure Window (H : SimpleGraph V) where
  u : V
  j : V
  b : V
  k : V
  v : V
  z : V
  w : V
  uj : H.Adj u j
  jb : H.Adj j b
  bk : H.Adj b k
  kv : H.Adj k v
  vz : H.Adj v z
  zw : H.Adj z w
  wu : H.Adj w u

namespace Window
variable (s : Window H)

def Paired (p : V → Ink) := p s.u = p s.v ∧ p s.j = p s.k

def Fit (p : V → Ink) (a y : Ink) :=
  a ≠ y ∧ a ≠ p s.u ∧ a ≠ p s.v ∧ a ≠ p s.z ∧ a ≠ p s.w ∧
  y ≠ p s.u ∧ y ≠ p s.j ∧ y ≠ p s.b ∧ y ≠ p s.k ∧ y ≠ p s.v

def Fill (p : V → Ink) := ∃ a y, s.Fit p a y

def mirror : Window H where
  u := s.v
  j := s.k
  b := s.b
  k := s.j
  v := s.u
  z := s.w
  w := s.z
  uj := s.kv.symm
  jb := s.bk.symm
  bk := s.jb.symm
  kv := s.uj.symm
  vz := s.wu.symm
  zw := s.zw.symm
  wu := s.vz.symm

@[simp] theorem mirror_twice : s.mirror.mirror = s := rfl

theorem flip_fill : s.mirror.Fill p ↔ s.Fill p := by
  unfold Fill Fit
  simp only [mirror]
  exact ⟨fun ⟨a,y,h⟩ => ⟨a,y,by tauto⟩,fun ⟨a,y,h⟩ => ⟨a,y,by tauto⟩⟩

/-- The colours at the last two sites coincide in pairs with the
two colours across the back, in one of the two orders. -/
def Aligned (p : V → Ink) := p s.b = p s.z ∧ p s.j = p s.w

variable {s}

private theorem spare3 (u z w : Ink) : ∃ a : Ink, a ≠ u ∧ a ≠ z ∧ a ≠ w :=
  (show ∀ x y z : Ink, ∃ t : Ink, t ≠ x ∧ t ≠ y ∧ t ≠ z by decide +kernel) u z w

theorem obstruction (ok : Vertex.Proper H p) (e : s.Paired p) (bad : ¬s.Fill p) :
    s.Aligned p ∨ s.mirror.Aligned p := by
  obtain ⟨a,u,z,w⟩ := spare3 (p s.u) (p s.z) (p s.w)
  obtain ⟨y,c,h,r⟩ := spare3 (p s.u) (p s.j) (p s.b)
  have eq : a = y := by
    by_contra n
    exact bad ⟨a,y,n,u,e.1 ▸ u,z,w,c,h,r,e.2 ▸ h,e.1 ▸ c⟩
  subst y
  have two : ∀ t : Ink, a ≠ t → p s.u ≠ t → t = p s.z ∨ t = p s.w := by
    intro t ht dt
    exact (show ∀ i j k l : Ink, i ≠ j → i ≠ k → i ≠ l → ∀ t, i ≠ t → j ≠ t →
      k ≠ l → j ≠ k → j ≠ l → t = k ∨ t = l by decide +kernel)
      a (p s.u) (p s.z) (p s.w) u z w t ht dt (ok s.zw)
        (e.1.symm ▸ ok s.vz) (ok s.wu).symm
  have both : p s.b ≠ p s.u := by
    intro same
    have d := ok s.uj
    obtain ⟨t,tj,tu,ta⟩ := spare3 (p s.j) (p s.u) a
    exact bad ⟨a,t,ta.symm,u,e.1 ▸ u,z,w,tu,tj,same.symm ▸ tu,e.2 ▸ tj,e.1 ▸ tu⟩
  rcases two _ r both.symm with j|j <;> rcases two _ h (ok s.uj) with k|k
  · exact (ok s.jb (k.trans j.symm)).elim
  · exact .inl ⟨j,k⟩
  · exact .inr ⟨j,e.2.symm.trans k⟩
  · exact (ok s.jb (k.trans j.symm)).elim

end Window

end
end FourColor.Augment.Local.Straight
