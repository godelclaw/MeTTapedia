import MettapediaFourColor.FiveRingRelay

/-!
# A conserved pairing of the four colours on a pentagonal seam

Read a consecutive x,y,x. The partition into the pair {x,y} and the
other two colours is independent of the reading. Its name is the partner
of 0, numbered from 0. No colour is required to be absent.
-/
namespace FourColor.FiveRingReturn
open FiveCylinder FiveBandPalette

abbrev Key := Fin 3

def pair (x y : Colour) : Key :=
  if (x.val < 2) = (y.val < 2) then 0
  else if x.val%2 = y.val%2 then 1 else 2

def Mark (k : Key) (a : Word) : Prop :=
  ∃ i, a i = a (i+1+1) ∧ pair (a i) (a (i+1)) = k

theorem echo {a : Word} (h : rim a) : ∃ i, a i = a (i+1+1) := by
  by_contra! diff
  have inj : Function.Injective a := by
    intro i j e
    have cases : ∀ i j : Column, i = j ∨ i+1 = j ∨ i+1+1 = j ∨ j+1 = i ∨ j+1+1 = i :=
      by decide +kernel
    rcases cases i j with r | r | r | r | r
    · exact r
    · exact absurd (by rwa [r] : a i = a (i+1)) (h _)
    · exact absurd (by rwa [r] : a i = a (i+1+1)) (diff _)
    · exact absurd (by rw [r,e] : a j = a (j+1)) (h _)
    · exact absurd (by rw [r,e] : a j = a (j+1+1)) (diff _)
  have := Fintype.card_le_of_injective a inj
  simp [Column] at this

theorem unique_key {a : Word} (h : rim a) : ∃! k, Mark k a := by
  obtain ⟨i,e⟩ := echo h
  refine ⟨_,⟨i,e,rfl⟩,?_⟩
  rintro k ⟨j,f,rfl⟩
  have flip : ∀ x y, pair x y = pair y x := by decide +kernel
  have cases : ∀ i j : Column, i = j ∨ i+1 = j ∨ j+1 = i ∨ i+1+1 = j ∨ j+1+1 = i :=
    by decide +kernel
  have wrap : ∀ i : Column, i+1+1+1+1+1 = i := by decide +kernel
  rcases cases i j with r | r | r | r | r
  · rw [r]
  · rw [← r,← e,flip]
  · rw [← r,← f,flip]
  · rw [← r] at f
    exact absurd (f.symm.trans (e.symm.trans (congrArg a (wrap i).symm))) (h _)
  · rw [← r] at e
    exact absurd (e.symm.trans (f.symm.trans (congrArg a (wrap j).symm))) (h _)

theorem read_mark (j : Column) (k : Key) (a : Word) :
    Mark k (readAt a j) ↔ Mark k a := by
  constructor
  · rintro ⟨i,h,p⟩
    exact ⟨j+i,by simpa only [readAt,add_assoc] using h,by simpa [readAt,add_assoc] using p⟩
  · rintro ⟨i,h,p⟩
    refine ⟨i-j,?_,?_⟩
    · simpa only [readAt,← add_assoc,add_sub_cancel] using h
    · simpa only [readAt,← add_assoc,add_sub_cancel] using p

/-- If two consecutive colours belong to one pair then the vertex of
the adjacent triangle belongs to the opposite pair. -/
def side (k : Key) (x : Colour) : Bool := decide (x = 0 ∨ x.val = k.val + 1)

private theorem side_pair : ∀ k x y, x ≠ y → (side k x = side k y ↔ pair x y = k) :=
  by decide +kernel

theorem triangle : ∀ k x y z, x ≠ y → z ≠ x → z ≠ y →
    side k x = side k y → side k z ≠ side k x := by decide +kernel

private theorem three : ∀ k x y z, x ≠ y → y ≠ z →
    side k x = side k y → side k y = side k z → x = z := by decide +kernel

private theorem marked {k : Key} {a : Word} (h : rim a) (i : Column)
    (l : side k (a i) = side k (a (i + 1)))
    (r : side k (a (i + 1)) = side k (a (i + 1 + 1))) : Mark k a :=
  ⟨i,three k _ _ _ (h i) (h _) l r,(side_pair k _ _ (h i)).mp l⟩

/-- Two forced bits on the next rim. Either they extend to a triple,
or their two neighbours agree on the other bit. The central column
is then forced by the opposite edge of the first rim. -/
private theorem bits : ∀ a b c d e f g h : Bool,
    d ≠ a → e ≠ a → (b = a → f ≠ a) → (c = a → h ≠ a) → (b = c → g ≠ b) →
    (h = d ∧ d = e) ∨ (d = e ∧ e = f) ∨ (f = g ∧ g = h) := by decide +kernel

theorem conserved {a b : Word} {k : Key} (ab : joins a b) (p : Mark k a) :
    Mark k b := by
  obtain ⟨i,x,key⟩ := p
  let j := i+1
  let l := j+1
  let t := l+1
  let u := t+1
  have wrap : u+1 = i := by change i+1+1+1+1+1 = i; fin_cases i <;> rfl
  have rule (v) := triangle k _ _ _ (ab.1 v) (ab.2.2 v).1 (ab.2.2 v).2
  have same := (side_pair k _ _ (ab.1 i)).mpr key
  change side k (a i) = side k (a j) at same
  change a i = a l at x
  have right : side k (b j) ≠ side k (a i) := by
    rw [same]
    exact rule j (same.symm.trans (congrArg (side k) x))
  have mid : side k (a t) = side k (a i) → side k (b l) ≠ side k (a i) := by
    rw [x]; exact fun e => rule l e.symm
  have left : side k (a u) = side k (a i) → side k (b u) ≠ side k (a i) := by
    intro e
    rw [← e]
    exact rule u (by rw [wrap,e])
  rcases bits _ _ _ _ _ _ _ _ (rule i same) right mid left (rule t) with h | h | h
  · exact marked ab.2.1 u (by rw [wrap]; exact h.1) (by rw [wrap]; exact h.2)
  · exact marked ab.2.1 i h.1 h.2
  · exact marked ab.2.1 l h.1 h.2

end FourColor.FiveRingReturn
