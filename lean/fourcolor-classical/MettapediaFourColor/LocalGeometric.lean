import MettapediaFourColor.LocalPairChoice
import MettapediaFourColor.LocalClockOrbit
import MettapediaFourColor.LocalTerminal
import MettapediaFourColor.LocalBand
import MettapediaFourColor.LocalRings
import MettapediaFourColor.LocalPuncture

/-!
# The remaining selection question

Every input below has only one unmatched pair at the chosen signs.
It has no long alternating band or mixing collar, and every pentagon
admits the long clock obstruction. Showing strict gain or a saving
at equal deficiency on these inputs would suffice. The implication
is open. The reduction of the input class is proved here.
-/
namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24TwoEdgeCutMinimality Rails
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {p : V → F2} {D : Finset V}

omit [DecidableRel G.Adj] in
theorem Least.of_no_gain (a : Good G p) (e : ¬∃ q, Better G p q) : Least G p := by
  refine ⟨a,fun q h => le_of_not_gt fun t => e ⟨q,h,.inl ((improves a h).mp t)⟩,?_⟩
  intro q h eq
  have b := accounting a h
  have c := delta (req G p) (req G q)
  by_contra! less
  apply e
  refine ⟨q,h,.inr ⟨by omega,?_⟩⟩
  unfold released
  omega

theorem gain_of_tait (g : Geometry G) (a : Narrow G p D) (t : TaitColorable G) :
    ∃ q, Better G p q := by
  obtain ⟨q,b,u⟩ := zero_of_tait g t
  exact ⟨q,b,.inl ((improves a.core.good b).mp (by rw [u,a.small]; decide))⟩

structure Residual (G : SimpleGraph V) (R : V → V → V) (p : V → F2)
    (D : Finset V) : Prop where
  narrow : Narrow G p D
  separated : ∀ x y, x ∈ D → y ∈ D → p x ≠ p y →
    ∃ M, State G M p ∧ (∀ i, Free M i ↔ i = x ∨ i = y) ∧
      (∃ B, Full (G \ M) B) ∧ (∀ B, Full (G \ M) B → ¬(G \ B).Reachable x y)
  connected : (G \ req G p).Connected
  punctured : ∀ x y, x ∈ D → y ∈ D → p x ≠ p y →
    (∀ i, G.Adj x i → i ∈ loose G p) → (∀ i, G.Adj y i → i ∈ loose G p) →
    (away G p {x,y}).Preconnected
  noRows : ∀ h pos n k, IsEmpty (Rings G h pos n k)
  noBand : ∀ {I : Type} [Fintype I] [Nonempty I] {C E : Frame G I}
    {P Q : Equiv.Perm I} {n}, Band C E P Q n → Circuit P Q → ¬Long I n
  noCollar : ∀ {I : Type} [Fintype I] {C E : Frame G I} (ls : List (List (Event I))),
    Collar C E ls.flatten → ls.flatten ≠ [] → (∀ l ∈ ls, Complete l) →
      ls.length + 1 < (words I).card
  singles : ∀ x y, G.Adj x y → ∃ F H, Partner G F H x y
  sites : ∀ {F H x y}, Partner G F H x y → ¬(G \ F).Reachable x y ∧
    ∀ i j, Site G F i j ↔ Link G F x y i j
  pentagon : ∃ i j k l m, Rim G R i j k l m
  clocks : ∀ {i j k l m}, Rim G R i j k l m → ∃ d, Clock.Orbit G R i j k l m d

variable [DecidableEq V] (data : Data G)
  (sphere : BridgelessSphericalCubicMapData data.toRotationSystem)

include sphere in
theorem residual (g : Geometry G) (five : CyclicallyFiveEdgeConnected G)
    (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
    (a : Narrow G p D) (e : ¬∃ q, Better G p q) : Residual G (around data) p D := by
  have nt : ¬TaitColorable G := fun h => e (gain_of_tait g a h)
  have l := Least.of_no_gain a.core.good e
  refine ⟨a,?_,l.alternating g five,fun _ _ => l.pair g five a.core,
    fun _ _ _ _ => ⟨fun h => nt (h.colour g)⟩,?_,?_,?_,?_,has_rim data sphere g,?_⟩
  · intro x y hx hy sep
    obtain ⟨M,B,s,ends,b⟩ := a.core.expose_with_complement g a.small hx hy sep
    refine ⟨M,s,ends,⟨B,b⟩,?_⟩
    intro K k path
    obtain ⟨q,t,f⟩ := Route.terminal_of_pair g s k
      (fun e => sep (congrArg p e)) ends path
    exact nt (terminal g.triples t f)
  · intro I _ _ C E P Q n b c h
    exact nt (b.exclusion g c h all)
  · intro I _ C E ls c n t
    exact lt_of_not_ge fun b => nt (Rails.exclusion g ls c n t b all)
  · intro x y xy
    obtain ⟨_,s⟩ := all x y xy
    obtain ⟨_,_,u⟩ := s.equalize g nt
    exact u.partners g
  · intro F H x y h
    exact ⟨h.split g nt,fun _ _ => h.sites g (h.split g nt)⟩
  intro i j k l m rim
  obtain ⟨_,s⟩ := all l m rim.lm
  exact Clock.supply data sphere g nt rim s

def ResidualGain : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (data : Data G), BridgelessSphericalCubicMapData data.toRotationSystem →
    CubicDualInternallySixConnected G → 20 ≤ Fintype.card V → Geometry G →
    (∀ i j, G.Adj i j → ∃ f, Single G i j f) →
    ∀ p D, Residual G (around data) p D → ∃ q, Better G p q

theorem onePair_of_residual (h : ResidualGain) : OnePair := by
  intro V _ _ G _ data sphere internal count g all p D a
  exact Classical.byContradiction fun e =>
    e (h G data sphere internal count g all p D (residual data sphere g internal.1 all a e))

end
end FourColor.Augment.Local
