import MettapediaFourColor.LocalPortPulseTurn

/-!
# A twenty-position clock on actual pentagon openings
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally.Pulse
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Binary.Restore
variable {W : Type} {G : SimpleGraph W} {x i j : W} {p q : W → Ink}
  {a b c d e f : Ink} {z : Fin 5 → W} {S : Finset (W → Ink)}
  {X : W → Prop} {C : Set W} {E : Finset G.Dart}

variable [Fintype W]

def tick (E : Finset G.Dart) (x : W) (p : W → Ink) (k : Fin 5) (a b c : Ink) :=
  (5 * (sign G x p a + 2 * score E x p a b c) + 12 * k.val) % 20

def At (E : Finset G.Dart) (x : W) (z : Fin 5 → W) (p : W → Ink) (t : ℕ) :=
  ∃ (k : Fin 5) (a b c d : Ink),
    Readout p (start z k) a b c d ∧ tick E x p k a b c = t

def Turn (G : SimpleGraph W) (x : W) (E : Finset G.Dart)
    (z : Fin 5 → W) (p q : W → Ink) :=
  ∃ (k : Fin 5) (a b c d : Ink),
    Readout p (start z k) a b c d ∧ Beat G x E (start z k) a b c d p q

theorem unique_tick {s t : ℕ} (a : At E x z p s) (b : At E x z p t) : s = t := by
  obtain ⟨i,u,v,r,w,g,rfl⟩ := a
  obtain ⟨j,l,n,f,b,h,rfl⟩ := b
  have e : i = j := agree g (by simpa only [start,add_zero] using h.first.trans h.second.symm)
  subst j
  rw [← h.first,← g.first,← h.gap,← g.gap,← h.left,← g.left]

omit [Fintype W] in
theorem offset (z : Fin 5 → W) (i : Fin 5) :
    turn (start z i) = start z (i+3) := by
  funext j
  simp [turn,start,add_comm,add_left_comm]

variable [G.LocallyFinite] {R : Data G}

theorem shift (l : Law G R x z S) (i : Fin 5) : Law G R x (start z i) S :=
  ⟨l.toLocked.start i,l.geo,l.con,l.five,l.euler⟩

theorem display (l : Law G R x z S) (hp : p ∈ S) :
    ∃ t, At E x z p t := by
  obtain ⟨i,h⟩ := duplicate l.toLocked hp
  have m := describe (l.toLocked.start i) hp (by simpa only [start,add_zero] using h)
  exact ⟨_,i,_,_,_,_,m,rfl⟩

theorem supplied (l : Law G R x z S) (o : Orient G (· ≠ x) E) (hp : p ∈ S) :
    ∃ q, Turn G x E z p q := by
  obtain ⟨_,i,_,_,_,_,m,_⟩ := display (E := E) l hp
  obtain ⟨q,h⟩ := can_turn (shift l i) o hp m
  exact ⟨q,i,_,_,_,_,m,h⟩

/-- The two signs give a step modulo four. Moving the first
port by three gives a step modulo five, with the scales chosen
so that both become one. -/
theorem next (l : Law G R x z S) (o : Orient G (· ≠ x) E) (hp : p ∈ S)
    (h : Turn G x E z p q) {t : ℕ} (g : At E x z p t) :
    Vertex.Route (holeAt G x) p q ∧ q ∈ S ∧ At E x z q ((t+1)%20) := by
  obtain ⟨i,a,b,c,d,m,k⟩ := h
  have h₀ : At E x z p (tick E x p i a b c) := ⟨i,_,_,_,_,m,rfl⟩
  have e := unique_tick g h₀
  obtain ⟨r,w,f,j⟩ := step (shift l i) o hp m k
  have hq := along l.closed hp r
  have right := (parity (shift l i).turn hq w).right
  have v := rebase o (l.closed.good q hq) m.toNames
  rw [offset] at w
  refine ⟨r,hq,i+3,_,_,_,_,w,?_⟩
  rw [e]
  unfold tick
  rw [Fin.val_add]
  norm_num
  omega


end
end FourColor.Augment.Local.Port.Vertex.Tally.Pulse
