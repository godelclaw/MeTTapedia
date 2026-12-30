import MettapediaFourColor.LocalPortPulseRebase

/-!
# Turns with one optional hidden correction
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

def primary (G : SimpleGraph W) (x : W) (p : W → Ink) (z : Fin 5 → W) (a c : Ink) :=
  piece G (sites x p a c) (z 0)

def Extra (G : SimpleGraph W) (x : W) (E : Finset G.Dart) (a b c d : Ink)
    (p q : W → Ink) :=
  ∃ e f C, ((e = a ∧ f = c) ∨ (e = b ∧ f = d)) ∧ C ∈ away G x (sites x p e f) ∧
    oddPiece E C ∧ q = trade p e f C

/-- Turn the component at the first port. If its parity is even, also
turn one odd component of the same or complementary pair away from the rim. -/
def Beat (G : SimpleGraph W) (x : W) (E : Finset G.Dart) (z : Fin 5 → W)
    (a b c d : Ink) (p q : W → Ink) :=
  if oddPiece E (primary G x p z a c) then q = rotor G x z a c p
  else Extra G x E a b c d (rotor G x z a c p) q

omit [Fintype W] in
theorem saved_pair (m : Names a b c d) :
    sites x (trade p a c C) b d = sites x p b d := by
  funext i
  simp only [sites,holds m.ab.symm m.bc,holds m.ad.symm m.cd.symm]

variable [G.LocallyFinite] {R : Data G}

theorem can_turn (l : Law G R x z S) (o : Orient G (· ≠ x) E)
    (h : p ∈ S) (m : Readout p z a b c d) :
    ∃ q, Beat G x E z a b c d p q := by
  unfold Beat
  by_cases k : oddPiece E (primary G x p z a c)
  · simp only [ite_eq_left k,exists_eq]
  simp only [ite_eq_right k]
  rcases (supply l o h m).resolve_left k with ⟨C,hc,y⟩|⟨C,hc,y⟩
  · have eq : sites x (rotor G x z a c p) a c = sites x p a c := trade_pair
    exact ⟨_,a,c,C,.inl ⟨rfl,rfl⟩,eq.symm ▸ hc,y,rfl⟩
  have eq : sites x (rotor G x z a c p) b d = sites x p b d := saved_pair m.toNames
  exact ⟨_,b,d,C,.inr ⟨rfl,rfl⟩,eq.symm ▸ hc,y,rfl⟩

theorem corrected (l : Law G R x z S) (o : Orient G (· ≠ x) E)
    (hp : p ∈ S) (m : Readout p z c d b a) (k : Extra G x E a b c d p q) :
    Vertex.Route (holeAt G x) p q ∧ Readout q z c d b a ∧
    sign G x q c = sign G x p c ∧
    (score E x p a b c + score E x q a b c) % 2 = 1 := by
  obtain ⟨e,f,C,pair,hc,y,rfl⟩ := k
  obtain ⟨hc,off⟩ := Finset.mem_filter.mp hc
  have u : Names a b c d := ⟨m.cd.symm,m.ad.symm,m.bd.symm,m.ac.symm,m.bc.symm,m.ab⟩
  have ne : e ≠ f := by
    rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact u.ac
    exact u.bd
  have r := trading (l.closed.good p hp) hc ne
  have s := no_ports (e := e) (f := f) l.ring m off
  have t := parity l (along l.closed hp r) s
  exact ⟨r,s,same_sign m.toNames (parity l hp m) t,
    (exchanged u o (l.closed.good p hp) pair hc).trans y⟩

theorem step (l : Law G R x z S) (o : Orient G (· ≠ x) E)
    (hp : p ∈ S) (m : Readout p z a b c d) (k : Beat G x E z a b c d p q) :
    Vertex.Route (holeAt G x) p q ∧ Readout q (turn z) c d b a ∧
    sign G x p a + sign G x q c = 1 ∧
    (score E x p a b c + score E x q a b c) % 2 = 1 := by
  have hi : sites x p a c (z 0) := ⟨(l.ring.center _).ne.symm,.inl m.first⟩
  let t := rotor G x z a c p
  have r : Vertex.Route (holeAt G x) p t := trading (l.closed.good p hp) (present G hi) m.ac
  have h := along l.closed hp r
  have w := transfer m l.ring (tight l hp m)
  have f : sign G x p a + sign G x t c = 1 := by
    have j := (parity l.turn h w).left
    have eq : sign G x t b = sign G x p b := saved m.ab.symm m.bc
    rw [eq,(parity l hp m).gap] at j
    exact j
  have e : (score E x p a b c + score E x t a b c) % 2 =
      (size (primary G x p z a c) + sides E (primary G x p z a c)) % 2 :=
    exchanged m.toNames o (l.closed.good p hp) (.inl ⟨rfl,rfl⟩) (present G hi)
  unfold Beat at k
  split at k
  next v => exact k.symm ▸ And.intro r ⟨w,f,e.trans v⟩
  next v =>
    obtain ⟨r',w',f',e'⟩ := corrected l.turn o h w k
    refine ⟨r.trans r',w',?_,?_⟩
    · rw [f', f]
    unfold oddPiece at v
    change (score E x t a b c + score E x q a b c) % 2 = 1 at e'
    omega


end
end FourColor.Augment.Local.Port.Vertex.Tally.Pulse
