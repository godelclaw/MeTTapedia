import MettapediaFourColor.LocalMarkBarrier
import MettapediaFourColor.LocalThreeMatchings

/-!
# Local certificates for a closed partner class

The input gives three neighbours per vertex. A mate function describes
an entire matching. All local tests inspect vertices and their three
slots. The conclusion quantifies over arbitrary perfect matchings on
the actual graph, including choices absent from the certificate.
-/

namespace FourColor.Augment.Local.Slots
open SimpleGraph Mettapedia.GraphTheory.FourColor
variable {V : Type} {G F K : SimpleGraph V} {x y : V}
  {m n : V → V} {s : V → Fin 3 → V}

def matching (m : V → V) : SimpleGraph V where
  Adj i j := m i = j ∧ m j = i ∧ i ≠ j
  symm := ⟨fun _ _ h => ⟨h.2.1,h.1,Ne.symm h.2.2⟩⟩
  loopless := ⟨fun _ h => h.2.2 rfl⟩

def Valid (G : SimpleGraph V) (m : V → V) :=
  ∀ i, G.Adj i (m i) ∧ m (m i) = i

theorem Valid.chosen (h : Valid G m) (i : V) : (matching m).Adj i (m i) :=
  ⟨rfl,(h i).2,(h i).1.ne⟩

theorem Valid.full (h : Valid G m) : Full G (matching m) :=
  ⟨⟨fun {i _} e => e.1 ▸ (h i).1,fun ⦃_ _ _⦄ e f => e.1.symm.trans f.1⟩,fun i => ⟨_,h.chosen i⟩⟩

theorem Valid.pair (a : Valid G m) (b : Valid G n) (mark : m x = y)
    (share : ∀ i, m i = n i ↔ i = x ∨ i = y) :
    Partner G (matching m) (matching n) x y := by
  refine ⟨a.full,b.full,mark ▸ (a x).1,?_⟩
  have g : (matching m).Adj x y := mark ▸ a.chosen x
  have h : (matching n).Adj x y := by
    have e : n x = y := ((share x).mpr (.inl rfl)).symm.trans mark
    exact e ▸ b.chosen x
  intro i j
  rw [Sym2.eq_iff]
  constructor
  · intro c
    rcases (share i).mp (c.1.1.trans c.2.1.symm) with rfl|rfl
    · exact .inl ⟨rfl,a.full.unique c.1 g⟩
    exact .inr ⟨rfl,a.full.unique c.1 g.symm⟩
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact ⟨g,h⟩
  exact ⟨g.symm,h.symm⟩

def Covers (G : SimpleGraph V) (s : V → Fin 3 → V) :=
  ∀ ⦃i j⦄, G.Adj i j → ∃ k, s i k = j

/-- Each non-root reads its mate from the decision of an earlier neighbour. -/
def Scan (s : V → Fin 3 → V) (m n : V → V) (x y z : V) (r : V → ℕ) (p : V → V) :=
  ∀ i, i = x ∨ i = y ∨ i = z ∨
    (r (p i) < r i ∧ ∀ k, s i k ≠ m i →
      (s i k = p i ↔ n (p i) = i) → s i k = n i)

theorem Scan.forces {z : V} {r : V → ℕ} {p : V → V}
    (chain : Scan s m n x y z r p) (cover : Covers G s) (a : Valid G m) (b : Valid G n)
    (h : Partner G (matching m) (matching n) x y)
    (k : Partner G (matching m) K x y) (atSeed : K.Adj z (n z)) : K = matching n := by
  refine k.force b.full z r p n b.chosen h.mark.2 atSeed ?_
  intro i
  rcases chain i with l|l|l|⟨d,l⟩
  · exact .inl l
  · exact .inr (.inl l)
  · exact .inr (.inr (.inl l))
  refine .inr (.inr (.inr ⟨d,?_⟩))
  intro j e off eq
  obtain ⟨t,rfl⟩ := cover e
  exact l t (fun w => off (w.symm ▸ a.chosen i)) eq

theorem Covers.seed {z : V} {l : V → V}
    (cover : Covers G s) (a : Valid G m) (k : Partner G (matching m) K x y)
    (bx : z ≠ x) (by' : z ≠ y)
    (choices : ∀ t, s z t ≠ m z → s z t = n z ∨ s z t = l z) :
    K.Adj z (n z) ∨ K.Adj z (l z) := by
  obtain ⟨j,e⟩ := k.second.hit z
  obtain ⟨t,rfl⟩ := cover (k.second.sub e)
  have diff : s z t ≠ m z := by
    intro w
    have a' : (matching m).Adj z (s z t) := w.symm ▸ a.chosen z
    rcases Sym2.eq_iff.mp ((k.shared _ _).mp ⟨a',e⟩) with u|u
    · exact bx u.1
    exact by' u.1
  rcases choices t diff with u|u
  · exact .inl (u ▸ e)
  exact .inr (u ▸ e)

theorem Covers.flat {W : Type} {c : V → W} (cover : Covers G s) (a : Valid G m)
    (test : ∀ i t, s i t ≠ m i → c i = c (s i t)) :
    ∀ i j, (G \ matching m).Adj i j → c i = c j := by
  intro i j e
  obtain ⟨t,rfl⟩ := cover e.1
  exact test i t (fun w => e.2 (w.symm ▸ a.chosen i))

theorem Covers.colour (cover : Covers G s) (p : Fin 3 → V → V) (a : ∀ i, Valid G (p i))
    (use : ∀ i t, ∃ k, p k i = s i t) : TaitColorable G := by
  apply colour_of_three (fun k => matching (p k)) (fun k => (a k).full.toPairingChange)
  intro i j e
  obtain ⟨t,rfl⟩ := cover e
  obtain ⟨k,d⟩ := use i t
  exact ⟨k,d ▸ (a k).chosen i⟩

end FourColor.Augment.Local.Slots
