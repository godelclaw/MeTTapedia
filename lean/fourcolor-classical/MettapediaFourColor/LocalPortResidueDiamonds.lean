import MettapediaFourColor.LocalPortResidueProjection

/-!
# A hand certificate against a proposed class

Outside the reserved class only three colours remain. Two common
neighbours of an edge have the same colour. Identify them and
repeat, stopping as soon as the identification creates a loop.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Residues
namespace Diamonds
noncomputable section
set_option backward.isDefEq.respectTransparency false

abbrev Edges := List (ℕ × ℕ)
abbrev Move := ℕ × ℕ × ℕ × ℕ

def good (E : Edges) (q : ℕ → Ink) :=
  ∀ e ∈ E, q e.1 ≠ q e.2

def avoids (E : Edges) (q : ℕ → Ink) (c : Ink) :=
  ∀ e ∈ E, q e.1 ≠ c ∧ q e.2 ≠ c

def has (E : Edges) (x y : ℕ) :=
  E.contains (x,y) || E.contains (y,x)

def diamond (E : Edges) (x y i j : ℕ) :=
  has E i j && has E x i && has E x j && has E y i && has E y j

def fuse (x y : ℕ) (u : ℕ) := if u = y then x else u

def endsBadly (E : Edges) : List Move → Bool
  | [] => E.any fun e => e.1 == e.2
  | (x,y,i,j) :: ms => diamond E x y i j &&
    endsBadly (E.map (Prod.map (fuse x y) (fuse x y))) ms

variable {E : Edges} {q : ℕ → Ink} {c : Ink} {x y i j : ℕ}

theorem seen (h : good E q) (a : avoids E q c) (e : has E x y) :
    q x ≠ q y ∧ q x ≠ c ∧ q y ≠ c := by
  simp only [has,Bool.or_eq_true,List.contains_iff_mem] at e
  rcases e with k|k
  · exact ⟨h _ k,a _ k⟩
  exact ⟨(h _ k).symm,(a _ k).2,(a _ k).1⟩

theorem equal_tips :
    ∀ a b x y c : Ink, a ≠ c → b ≠ c → x ≠ c → y ≠ c →
      a ≠ b → x ≠ a → x ≠ b → y ≠ a → y ≠ b → x = y := by
  have fourth : ∀ a b x c : Ink, a ≠ c → b ≠ c → x ≠ c →
      a ≠ b → x ≠ a → x ≠ b → x = a + b + c := by decide +kernel
  intro a b x y c ac bc xc yc ab xa xb ya yb
  exact (fourth a b x c ac bc xc ab xa xb).trans (fourth a b y c ac bc yc ab ya yb).symm

theorem pinch (h : good E q) (a : avoids E q c) (t : diamond E x y i j) :
    q x = q y := by
  simp only [diamond,Bool.and_eq_true] at t
  obtain ⟨⟨⟨⟨l,m⟩,n⟩,s⟩,r⟩ := t
  obtain ⟨e,u,v⟩ := seen h a l
  exact equal_tips _ _ _ _ c u v (seen h a m).2.1 (seen h a s).2.1 e
    (seen h a m).1 (seen h a n).1 (seen h a s).1 (seen h a r).1

theorem exclude {ms : List Move} (p : endsBadly E ms) (h : good E q)
    (a : avoids E q c) : False := by
  induction ms generalizing E with
  | nil =>
    simp only [endsBadly,List.any_eq_true,beq_iff_eq] at p
    obtain ⟨e,t,w⟩ := p
    exact h _ t (congrArg q w)
  | cons m ms ih =>
    obtain ⟨x,y,i,j⟩ := m
    simp only [endsBadly,Bool.and_eq_true] at p
    have same (u) : q (fuse x y u) = q u := by
      unfold fuse
      split
      · subst u
        exact pinch h a p.1
      rfl
    apply ih p.2
    · intro e he
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp he
      change q (fuse x y b.1) ≠ q (fuse x y b.2)
      rw [same,same]
      exact h _ hb
    intro e he
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp he
    change q (fuse x y b.1) ≠ c ∧ q (fuse x y b.2) ≠ c
    rw [same,same]
    exact a _ hb

end
end Diamonds
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Residues
