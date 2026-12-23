import MettapediaFourColor.LocalConflictSwitch

/-!
# Reading a return from geometry alone

Start with the two edges leaving each marked end outside the retained
matching. Neither can occur in the next partner. Propagate by flipping
the bit at each turn off the matching. Together with the unmarked
matching edges, the false bits give exactly the edges that *every*
partner spares. For two complementary cycles this recovers the entire
detour graph and decides the next move without a partner as input.
-/
namespace FourColor.Augment.Local.Cap
open SimpleGraph Mettapedia.GraphTheory.FourColor Belt Partner
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} {G F H : SimpleGraph V} {x y i j k : V} {b : Bool}

inductive Trace (G F : SimpleGraph V) (x y : V) : V → V → Bool → Prop
  | start {i j : V} : (i = x ∨ i = y) → (G \ F).Adj i j → Trace G F x y i j false
  | rev {i j : V} {b : Bool} : Trace G F x y i j b → Trace G F x y j i b
  | turn {i j k : V} {b : Bool} : Trace G F x y i j b → (G \ F).Adj j k →
      Away x y j → i ≠ k → Trace G F x y j k (!b)

theorem Trace.edge (s : Trace G F x y i j b) : (G \ F).Adj i j := by
  induction s with
  | start _ e => exact e
  | rev _ ih => exact ih.symm
  | turn _ e _ _ _ => exact e

def safe (G F : SimpleGraph V) (x y : V) : SimpleGraph V where
  Adj i j := (F.Adj i j ∧ s(i,j) ≠ s(x,y)) ∨ Trace G F x y i j false
  symm := by
    constructor
    intro i j h
    rcases h with ⟨e,n⟩|t
    · exact .inl ⟨e.symm,by rwa [Sym2.eq_swap]⟩
    exact .inr t.rev
  loopless := ⟨fun _ h => h.elim (fun q => q.1.ne rfl) (fun q => q.edge.1.ne rfl)⟩

theorem Trace.spread (h : Belt.either G F x y i) (e : (G \ F).Adj i j) :
    ∃ b, Trace G F x y i j b := by
  have grow (v : V) (base : v = x ∨ v = y) (path : (G \ F).Reachable v i) :
      ∀ w, (G \ F).Adj i w → ∃ b, Trace G F x y i w b := by
    clear h e
    rw [reachable_iff_reflTransGen] at path
    induction path with
    | refl => exact fun _ d => ⟨_,.start base d⟩
    | @tail a c _ t ih =>
      intro w d
      by_cases endpt : c = x ∨ c = y
      · exact ⟨_,.start endpt d⟩
      obtain ⟨b,s⟩ := ih c t
      by_cases eq : a = w
      · subst w
        exact ⟨_,s.rev⟩
      exact ⟨_,s.turn d (not_or.mp endpt) eq⟩
  exact h.elim (fun p => grow x (.inl rfl) p j e) (fun p => grow y (.inr rfl) p j e)

variable [Fintype V] [DecidableRel G.Adj]

theorem Trace.read (s : Trace G F x y i j b) (g : Geometry G)
    (p : Partner G F H x y) : H.Adj i j ↔ b = true := by
  induction s with
  | @start a c t e =>
    have off : ¬H.Adj a c := by
      rcases t with rfl|rfl
      · exact fun h => e.2 ((p.second.unique h p.mark.2).symm ▸ p.mark.1)
      exact fun h => e.2 ((p.second.unique h p.mark.2.symm).symm ▸ p.mark.1.symm)
    exact iff_of_false off (by decide)
  | rev _ ih => exact ⟨fun h => ih.mp h.symm,fun b => (ih.mpr b).symm⟩
  | turn t e away ne ih => rw [alternate g p t.edge e away ne,ih]; simp

theorem safe_le (g : Geometry G) (p : Partner G F H x y) :
    safe G F x y ≤ G \ H := by
  rintro i j (⟨a,b⟩|t)
  · exact ⟨p.first.sub a,fun h => b ((p.shared _ _).mp ⟨a,h⟩)⟩
  exact ⟨t.edge.1,fun h => Bool.false_ne_true ((t.read g p).mp h)⟩

theorem traced (g : Geometry G) (p : Partner G F H x y)
    (seen : Belt.either G F x y i) (e : (G \ H).Adj i j) :
    (safe G F x y).Adj i j := by
  by_cases f : F.Adj i j
  · exact .inl ⟨f,fun h => e.2 (((p.shared _ _).mpr h).2)⟩
  obtain ⟨b,t⟩ := Trace.spread seen (show (G \ F).Adj i j from ⟨e.1,f⟩)
  cases b with
  | false => exact .inr t
  | true => exact (e.2 ((t.read g p).mpr rfl)).elim

theorem safe_iff (g : Geometry G) (p : Partner G F H x y) :
    (safe G F x y).Adj i j ↔ ∀ K, Partner G F K x y → (G \ K).Adj i j := by
  refine ⟨fun e _ q => safe_le g q e,fun all => ?_⟩
  have e := all H p
  by_cases f : F.Adj i j
  · exact .inl ⟨f,fun h => e.2 (((p.shared _ _).mpr h).2)⟩
  apply traced g p _ e
  by_contra miss
  obtain ⟨K,q,h⟩ := p.take_edge g (show (G \ F).Adj i j from ⟨e.1,f⟩)
    (fun t => miss (.inl t)) (fun t => miss (.inr t))
  exact (all K q).2 h

theorem safe_eq (g : Geometry G) (p : Partner G F H x y) (t : TwoCycles G F x y) :
    safe G F x y = G \ H :=
  le_antisymm (safe_le g p) fun i _ e => traced g p (t.2 i) e

/-- After selecting the legal site, the trace decides success of a
single exchange there. No final matching is part of the test. -/
theorem return_decision {u v : V} (g : Geometry G) (p : Partner G F H x y)
    (t : TwoCycles G F x y) (site : Site G F u v) :
    Escape G u v F 1 ↔ (safe G F u v).Reachable u v := by
  obtain ⟨K,q⟩ := site
  have move := t.move p q
  constructor
  · intro win
    cases win with
    | here h => exact (move.1 h).elim
    | step r e =>
      cases e with
      | here h => rwa [safe_eq g r move]
  exact fun h => .step q (.here (h.mono (safe_le g q)))

end
end FourColor.Augment.Local.Cap

namespace FourColor.Augment.Local.Slots
open SimpleGraph Cap
set_option backward.isDefEq.respectTransparency false
variable {V : Type} [DecidableEq V] {G K : SimpleGraph V} {s : V → Fin 3 → V}
  {m : V → V} {x y i j : V} {b : Bool}

private def nextSlot (s : V → Fin 3 → V) (m : V → V) (i j : V) : Fin 3 :=
  if s i 0 ≠ j ∧ s i 0 ≠ m i then 0 else if s i 1 ≠ j ∧ s i 1 ≠ m i then 1 else 2

/-- Trace backwards from one end of an off-matching edge. Running
out of steps gives no information. -/
def scanBack (s : V → Fin 3 → V) (m : V → V) (x y : V) :
    ℕ → V → V → Bool → Bool
  | 0,_,_,_ => false
  | n+1,i,j,b =>
    if i = x ∨ i = y then !b else
      let k := s i (nextSlot s m i j)
      decide (k ≠ j ∧ k ≠ m i) && scanBack s m x y n k i (!b)

theorem scanBack_sound (adj : ∀ v t, G.Adj v (s v t)) {n : ℕ}
    (e : (G \ matching m).Adj i j) (ok : scanBack s m x y n i j b) :
    Trace G (matching m) x y i j b := by
  induction n generalizing i j b with
  | zero => simp [scanBack] at ok
  | succ n ih =>
    rw [scanBack] at ok
    split at ok
    · rename_i h
      cases b
      · exact .start h e
      contradiction
    rename_i h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    have d : (G \ matching m).Adj i (s i (nextSlot s m i j)) :=
      ⟨adj _ _,fun f => ok.1.2 f.1.symm⟩
    simpa using (ih d.symm ok.2).turn e (not_or.mp h) ok.1.1

/-- A positive answer certifies the requested bit. No partner is an input. -/
def testBitAt (s : V → Fin 3 → V) (m : V → V) (x y : V) (n : ℕ) (i j : V) (b : Bool) :=
  if m i = j then decide ((i = x ∨ i = y) ↔ b = true)
  else scanBack s m x y n i j b || scanBack s m x y n j i b

theorem testBitAt_sound [Fintype V] [DecidableRel G.Adj]
    (adj : ∀ v t, G.Adj v (s v t)) (g : Geometry G)
    (p : Partner G (matching m) K x y) {n : ℕ} (e : G.Adj i j)
    (ok : testBitAt s m x y n i j b) : K.Adj i j ↔ b = true := by
  unfold testBitAt at ok
  split at ok
  · rename_i h
    rw [← of_decide_eq_true ok]
    subst j
    obtain ⟨v,f⟩ := p.first.hit i
    rw [f.1]
    constructor
    · intro l
      exact (Sym2.eq_iff.mp ((p.shared _ _).mp ⟨f,l⟩)).imp And.left And.left
    rintro (rfl|rfl)
    · rw [p.first.unique f p.mark.1]
      exact p.mark.2
    rw [p.first.unique f p.mark.1.symm]
    exact p.mark.2.symm
  rename_i h
  have off : (G \ matching m).Adj i j := ⟨e,fun f => h f.1⟩
  simp only [Bool.or_eq_true] at ok
  rcases ok with a|a
  · exact (scanBack_sound adj off a).read g p
  exact (scanBack_sound adj off.symm a).rev.read g p

end FourColor.Augment.Local.Slots
