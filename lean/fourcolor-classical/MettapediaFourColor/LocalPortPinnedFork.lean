import MettapediaFourColor.LocalPortPinnedMirror

/-!
# Where opposing links of two fields must cross
-/
namespace FourColor.Augment.Local.Port.Vertex.Pinned
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Port.Dual Dual.Moment RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {z : Fin 6 → W}

open Vertex.Exchange.Star.Double
open Wheel.Parallel.Ternary.ThreeFives.Diameter

variable {K L : SimpleGraph W} {i j : Fin 6}

/-- The two middle colours occur twice each around a common missing-colour vertex. -/
def PairAt (K : SimpleGraph W) (p : W → Ink) (x : W) (a : Ink) :=
  ∃ r s, r ≠ s ∧ K.Adj x r ∧ K.Adj x s ∧ p r = a ∧ p s = a

def Rays (H : SimpleGraph W) (p : W → Ink) (x : W) :=
  PairAt H p x (ink 1) ∧ PairAt H p x (ink 2)

def channel (H : SimpleGraph W) (p : W → Ink) (i : Fin 6) :=
  chains H p (doubleWord i + ink 3)

structure Joins (H : SimpleGraph W) (p : W → Ink) (z : Fin 6 → W)
    (i : Fin 6) (K : SimpleGraph W) : Prop where
  edges : K ≤ channel H p i
  link : K.Reachable (z i) (z (i+3))

theorem Joins.subgraph (J : Joins H p z i K) : K ≤ H :=
  fun _ _ e => (J.edges e).1

theorem Joins.hue (J : Joins H p z i K) (word : p ∘ z = doubleWord)
    {x} (path : K.Reachable (z i) x) : p x = doubleWord i ∨ p x = ink 3 := by
  have v := two_colours (path.mono J.edges)
  have e : p (z i) = doubleWord i := congrFun word i
  rw [e] at v
  exact v.imp_right fun h => h.trans ((show ∀ a : Ink, a+(a+ink 3) = ink 3 by
    decide +kernel) _)

theorem Joins.pair (J : Joins H p z i K) (word : p ∘ z = doubleWord)
    {x} (path : (trim K (z i) (z (i + 3))).Reachable (z i) x) (c : p x = ink 3) :
    PairAt K p x (doubleWord i) := by
  have out (t) : x ≠ z t := by
    intro eq
    have e : p (z t) = doubleWord t := congrFun word t
    rw [← eq,c] at e
    exact (show ∀ t, ink 3 ≠ doubleWord t by decide +kernel) t e
  obtain ⟨r,s,n,a,b⟩ := has_arms path (out _) (out _)
  have force {v} (h : K.Adj x v) : p v = doubleWord i := by
    have e := (J.edges h).2
    rw [c] at e
    exact (show ∀ a b : Ink, ink 3+a = b+ink 3 → a = b by decide +kernel) _ _ e
  exact ⟨r,s,n,a,b,force a,force b⟩

theorem crossing (disk : Divides H z)
    (word : p ∘ z = doubleWord) (word' : q ∘ z = doubleWord)
    (pos : i = 1 ∧ j = 2 ∨ i = 2 ∧ j = 1)
    (first : Joins H p z i K) (second : Joins H q z j L)
    (same : ∀ x, p x = doubleWord i ↔ q x = doubleWord i)
    (same' : ∀ x, p x = doubleWord j ↔ q x = doubleWord j) :
    ∃ x, K.Reachable (z i) x ∧ L.Reachable (z j) x ∧
      p x = ink 3 ∧ q x = ink 3 ∧
      PairAt K p x (doubleWord i) ∧ PairAt L q x (doubleWord j) := by
  have ac : Across i j (i+3) (j+3) 1 := by
    rcases pos with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
  obtain ⟨x,a,b⟩ := intersect disk ac ((sub _ _ _).trans first.subgraph)
    ((sub _ _ _).trans second.subgraph) (trimmed first.link) (trimmed second.link)
  have A := a.mono (sub _ _ _)
  have B := b.mono (sub _ _ _)
  have distinct : doubleWord i ≠ doubleWord j ∧ doubleWord i ≠ ink 3 ∧
      doubleWord j ≠ ink 3 := by
    rcases pos with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
  have I := first.hue word A
  have J := second.hue word' B
  have c := I.resolve_left fun l => J.elim
    (fun r => distinct.1 (((same x).mp l).symm.trans r))
    (fun r => distinct.2.1 (((same x).mp l).symm.trans r))
  have d := J.resolve_left fun r => distinct.2.2 (((same' x).mpr r).symm.trans c)
  exact ⟨x,A,B,c,d,first.pair word a c,second.pair word' b d⟩

end
end FourColor.Augment.Local.Port.Vertex.Pinned
