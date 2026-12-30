import MettapediaFourColor.HexTurnPrune

/-!
# An induced matching of adjacent degree-five pairs
-/
namespace FourColor.HexTurn
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open FourColor.Augment.Local.Port.Wheel.Parallel
open FourColor.Augment.Local.Port.Vertex.Exchange.Star.Double
open FourColor.Augment.Local.Port.Height.Flood
open FourColor.Augment.Local.Straight.Surround.Toll Fin.NatCast
variable {V : Type} {G : SimpleGraph V} [G.LocallyFinite] {R : Data G}
  {p q : V} {z : Fin 8 → V}

open Finset

/-- Distinct openings can meet on their rims. There is no edge
joining two of their interiors. -/
structure ArrayOfPairs {I : Type} (R : Data G) (d : I → Fin 8 → V) : Prop where
  chart : ∀ i, disk.Chart R (d i)
  free : ∀ i j, i ≠ j → ∀ x y, core (d i) x → core (d j) y → x ≠ y ∧ ¬ G.Adj x y

theorem many [Finite V] {S : Finset V} (geo : WheelGeometricDomain.Data R)
    (low : ∀ o ∈ S, G.degree o = 5) (live : Alive G S)
    {m : ℕ} (size : 14 * m < S.card)
    (hs : p ∈ S) (ht : q ∈ S) (e : G.Adj p q) :
    ∃ d : Fin (m+1) → Fin 8 → V, ArrayOfPairs R d ∧ d 0 0 = p ∧ d 0 1 = q ∧
      ∀ i w, core (d i) w → w ∈ S := by
  induction m generalizing S p q with
  | zero =>
    obtain ⟨z,h,rfl,rfl⟩ := read geo e (low p hs) (low q ht)
    refine ⟨fun _ => z, ⟨fun _ => h, ?_⟩, rfl,rfl,?_⟩
    · intro i j ne
      exact (ne (by omega)).elim
    intro i w a
    exact a.elim (fun v => v.symm ▸ hs) (fun v => v.symm ▸ ht)
  | succ m ih =>
    obtain ⟨U,sub,away,ok,lim⟩ := prune geo low live hs ht e
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < U.card by omega)
    obtain ⟨y,hy⟩ := ok hx
    obtain ⟨u,v⟩ := mem_friends.mp hy
    obtain ⟨d,a,_,_,inside⟩ := ih (fun o m => low o (sub m)) ok (by omega) hx u v
    obtain ⟨z,h,rfl,rfl⟩ := read geo e (low p hs) (low q ht)
    let w : Fin (m + 1 + 1) → Fin 8 → V := Fin.cons z d
    have link (i t r) (s : core (d i) t) (b : core z r) : t ≠ r ∧ ¬ G.Adj t r := by
      have l := away _ (inside _ _ s)
      rcases b with rfl|rfl
      · exact ⟨l.1,fun v => l.2.2.1 v.symm⟩
      exact ⟨l.2.1,fun v => l.2.2.2 v.symm⟩
    refine ⟨w,⟨?_,?_⟩,rfl,rfl,?_⟩
    · intro i
      cases i using Fin.cases
      · exact h
      exact a.chart _
    · intro i j ne s t m n
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact (ne rfl).elim
      · rename_i j
        have l := link j t s n m
        exact ⟨l.1.symm,fun v => l.2 v.symm⟩
      · rename_i i
        exact link i _ _ m n
      rename_i i j
      exact a.free i j (fun v => ne (congrArg Fin.succ v)) _ _ m n
    intro i v u
    cases i using Fin.cases
    · exact u.elim (fun t => t.symm ▸ hs) (fun t => t.symm ▸ ht)
    rename_i j
    exact sub (inside j v u)

theorem supplied [Fintype V] (geo : WheelGeometricDomain.Data R)
    (contacts : Contacts G) (dx : G.degree p = 5) (dy : G.degree q = 5) (e : G.Adj p q) :
    ∃ d : Fin 2 → Fin 8 → V, ArrayOfPairs R d ∧ d 0 0 = p ∧ d 0 1 = q := by
  obtain ⟨d,h,x,y,_⟩ := many geo (fun _ m => (mem_involved.mp m).1) awake
    (m := 1) contacts.vertices (mem_involved.mpr ⟨dx,q,e,dy⟩)
    (mem_involved.mpr ⟨dy,p,e.symm,dx⟩) e
  exact ⟨d,h,x,y⟩

end
end FourColor.HexTurn
