import MettapediaFourColor.LocalPortRegionContacts

/-!
# Simultaneous tests at actual openings in the residual geometry

Each selected matching keeps its partner, the side of the pentagon
and the four possible destinations. If an immediate escape is found
instead, use the resulting colouring for strict progress.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {K : SimpleGraph V} [DecidableRel K.Adj]
  {D : Data K} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem) (g : Geometry K)
  {F H M C : SimpleGraph V} {p : Face D → Ink} {i j k l x y : V}
variable {ι : Type}

def Entry (D : Data K) (P : ι → Face D → Ink) (e : Sym2 V) :=
  ∃ d : K.Dart, ∃ F H, d.edge = e ∧ ShortFaces.short D.toRotationSystem d ∧
    Partner K F H d.fst d.snd ∧ (∀ r, Hits D F (P r)) ∧ Contact.FourWays D F H d

include sphere g in
theorem entries [Fintype ι] (P : ι → Face D → Ink) (tests : ∀ i, Demand D (P i))
    {z : V → F2} {U : Finset V} (state : Residual K (around D) z U) :
    (∃ t, Better K z t) ∨
    24 ≤ ((contacts D).filter (Entry D P)).card + (Fintype.card ι).choose 2 := by
  by_cases ok : ∃ t, Better K z t
  · exact .inl ok
  right
  have nt : ¬TaitColorable K := fun h => ok (gain_of_tait g state.narrow h)
  apply (contact_bound sphere g).trans
  apply (robust_bound sphere g P tests (contacts D)).trans
  apply Nat.add_le_add_right
  apply Finset.card_le_card
  intro e he
  obtain ⟨on,good⟩ := Finset.mem_filter.mp he
  refine Finset.mem_filter.mpr ⟨on,?_⟩
  obtain ⟨d,h,q⟩ := Finset.mem_image.mp on
  have short : ShortFaces.short D.toRotationSystem d := (Finset.mem_filter.mp h).2
  obtain ⟨F,H,b⟩ := state.singles _ _ d.adj
  have ready : ∃ M N, Partner K M N d.fst d.snd ∧ ∀ i, Hits D M (P i) := by
    rcases good d F H q b with u|u
    · exact ⟨F,H,b,u⟩
    exact ⟨H,F,b.symm,u⟩
  obtain ⟨M,N,t,hit⟩ := ready
  refine ⟨d,M,N,q,short,t,hit,?_⟩
  have lo : 5 ≤ ShortFaces.across D.toRotationSystem d := Contact.girth D sphere g _
  have hi := short.2
  rcases Contact.four D sphere g d short.1 (by omega) t with u|u|u
  · exact (nt (u.colour t g)).elim
  · exact (nt (u.colour t.symm g)).elim
  exact u

include sphere g in
theorem seven_entries (P : Fin 7 → Face D → Ink) (tests : ∀ i, Demand D (P i))
    {z : V → F2} {U : Finset V} (state : Residual K (around D) z U) :
    (∃ t, Better K z t) ∨ 3 ≤ ((contacts D).filter (Entry D P)).card := by
  rcases entries sphere g P tests state with a|b
  · exact .inl a
  rw [show (Fintype.card (Fin 7)).choose 2 = 21 by decide +kernel] at b
  right
  omega


end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
