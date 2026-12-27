import MettapediaFourColor.LocalPortShoreVariation

/-!
# Read each parity response directly from its exposed vertex
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Shore
open Fence Dual.Moment.Phase.Region.Splice.Barrier
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G M B H : SimpleGraph V} [DecidableRel G.Adj]
  {p : V → F2} {a : F2} {R S D : Finset V} {x y : V}

def inside (H : SimpleGraph V) (R : Finset V) : SimpleGraph V where
  Adj i j := H.Adj i j ∧ i ∈ R ∧ j ∈ R
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

omit [Fintype V] [DecidableEq V] in
theorem travel (h : Carries H R x) :
    Carries H R y ↔ (inside H R).Reachable x y := by
  constructor
  · intro l
    let S := R.filter ((inside H R).Reachable x)
    have u : Sealed H R S := by
      refine ⟨Finset.filter_subset _ _,?_⟩
      intro i j e a b
      obtain ⟨k,v⟩ := Finset.mem_filter.mp a
      exact Finset.mem_filter.mpr ⟨b,v.trans (Adj.reachable
        (show (inside H R).Adj i j from ⟨e,k,b⟩))⟩
    have q := (h.2 S u).mpr (Finset.mem_filter.mpr ⟨h.1,.rfl⟩)
    exact (Finset.mem_filter.mp ((l.2 S u).mp q)).2
  intro path
  have v := FourColor.Augment.Local.Route.stays.walk
    (show FourColor.Augment.Local.Route.stays (inside H R) (· ∈ red H R)
      from fun _ _ i e => (closed_red _ _).2 e.1 i e.2.2)
    (red_iff.mpr h) path
  exact red_iff.mp v

theorem Tight.unique_free (t : Tight G p a R) (g : Geometry G)
    (s : State G M p) (r : rank M = 2) :
    (R.filter (Free M)).card = 1 := by
  have eq : R.filter (Free M) = (minus p a R).filter (Free M) := by
    ext i
    simp only [minus,Finset.mem_filter]
    exact ⟨fun h => ⟨⟨h.1,t.sign g s r h.2 h.1⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  rw [eq,(t.forced_split g s r).2.1]

theorem Tight.carries (t : Tight G p a R) (g : Geometry G) (s : State G M p)
    (r : rank M = 2) (b : Full (G \ M) B) (mx : x ∈ R) (f : Free M x) :
    Carries (G \ B) R x := by
  refine ⟨mx,fun S z => ?_⟩
  have h := restrict z (keeps s b)
  have no : ports M S = 0 := (no_ports _ _).mpr fun _ _ e i =>
    h.2 e i ((t.closed g s r e).mp (h.1 i))
  have eq := matching (G := G) (M := M) ⟨s.sub,s.unique⟩ S
  obtain ⟨k,u⟩ := split M S
  have one := t.unique_free g s r
  have v : S.filter (Free M) ⊆ R.filter (Free M) := Finset.filter_subset_filter _ z.1
  have bound := (Finset.card_le_card v).trans_eq one
  have fx : x ∈ R.filter (Free M) := Finset.mem_filter.mpr ⟨mx,f⟩
  constructor
  · intro odd
    have same := Finset.eq_of_subset_of_card_le v (by omega)
    rw [← same] at fx
    exact (Finset.mem_filter.mp fx).1
  intro i
  have pos : 0 < (S.filter (Free M)).card := Finset.card_pos.mpr
    ⟨x,Finset.mem_filter.mpr ⟨i,f⟩⟩
  omega

theorem Tight.read (t : Tight G p a R) (g : Geometry G) (s : State G M p)
    (r : rank M = 2) (b : Full (G \ M) B) (mx : x ∈ R) (f : Free M x) :
    Carries (G \ B) R y ↔ (inside (G \ B) R).Reachable x y :=
  travel (t.carries g s r b mx f)

end Shore

end
end FourColor.Augment.Local.Port.Height
