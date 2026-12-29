import MettapediaFourColor.LocalPortPackSpots
import MettapediaFourColor.LocalPortStretch
import MettapediaFourColor.LocalPortSeamGuide

/-!
# Temporarily completing a rim with vacant neighbours

The remaining vacancies can have arbitrary locations. Give each vacant
rim position a temporary colour avoiding its predecessor and successor.
Every extra edge lies on the rim. Forgetting the extra edges splits a
whole component into whole components of the original exterior.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Pentads
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap EvenWheelBoundaryReading
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {t s u : Finset W} {h x y : W} {p q r : W → Ink}

variable {n : ℕ} [NeZero n] {z : Fin n → W}

theorem complete_rim (dist : Function.Injective z)
    (edges : ∀ i, G.Adj (z i) (z (i + 1))) (ok : Vertex.Proper (erase G (· ∈ t)) p) :
    ∃ q, Vertex.Route (erase G (· ∈ t)) p q ∧ Vertex.Proper (traced (erase G (· ∈ t)) z) q := by
  classical
  let E := erase G (· ∈ t)
  have extend (u : Finset (Fin n)) :
      ∃ q, Vertex.Route E p q ∧ ∀ j, (z j ∉ t ∨ j ∈ u) →
        (z (j + 1) ∉ t ∨ j + 1 ∈ u) → q (z j) ≠ q (z (j + 1)) := by
    induction u using Finset.induction_on with
    | empty =>
      exact ⟨p,.refl,fun _ a b => ok ⟨by simpa using a,by simpa using b,edges _⟩⟩
    | @insert i u _ ih =>
      obtain ⟨q,l,s⟩ := ih
      by_cases m : z i ∈ t
      · obtain ⟨c,left,right⟩ := (show ∀ a b : Ink, ∃ d, d ≠ a ∧ d ≠ b by decide +kernel)
          (q (z (i - 1))) (q (z (i + 1)))
        refine ⟨_,l.trans (isolated m q c),fun j a b => ?_⟩
        have ij := (edges j).ne
        by_cases f : j = i
        · subst j
          rwa [Function.update_self,Function.update_of_ne ij.symm]
        by_cases g : j + 1 = i
        · subst i
          rw [Function.update_self,Function.update_of_ne ij]
          simpa using left.symm
        rw [Function.update_of_ne (dist.ne f),Function.update_of_ne (dist.ne g)]
        exact s _ (by simpa [f] using a) (by simpa [g] using b)
      refine ⟨q,l,fun j a b => s j ?_ ?_⟩
      · rcases a with h|a
        · exact .inl h
        rcases Finset.mem_insert.mp a with e|h
        · exact .inl (e.symm ▸ m)
        exact .inr h
      rcases b with h|b
      · exact .inl h
      rcases Finset.mem_insert.mp b with e|h
      · exact .inl (e.symm ▸ m)
      exact .inr h
  obtain ⟨q,w,u⟩ := extend Finset.univ
  exact ⟨q,w,trace_proper (Vertex.route_proper ok w) (fun j => u j (by simp) (by simp))⟩

def SevenCuts (R : Data G) : Prop :=
  ∀ ⦃x⦄ {r : Fin 7 → W}, RimAt R x r → Divides (erase G (· = x)) r

theorem SevenCuts.under (d : SevenCuts R) {r : Fin 7 → W} (rim : RimAt R x r) (m : x ∈ t) :
    Divides (erase G (· ∈ t)) r := by
  intro w a i turn
  obtain ⟨j,n,u,g,v,k⟩ := d rim w a i turn
  refine ⟨j,n,u,g,?_,k⟩
  intro a b e same
  exact v ⟨fun h => e.1 (h.symm ▸ m),fun h => e.2.1 (h.symm ▸ m),e.2.2⟩ same

open Packs

theorem seven_send [Finite W] [DecidableEq W] [G.LocallyFinite] (d : Triple.Atlas R)
    (cut : SevenCuts R)
    {r : Fin 7 → W} (rim : RimAt R x r) {a b : Fin 7} (e : Heptagon.Spread a b)
    (m : x ∈ t) (ok : Vertex.Proper (erase G (· ∈ t)) p) :
    ∃ i, (i = 0 ∨ i = a ∨ i = b) ∧ ∃ q, Vertex.Route (erase G (· ∈ t)) p q ∧
      Vertex.Proper (erase G (· ∈ (Insert.insert (r i) t).erase x)) q := by
  let E := erase G (· ∈ t)
  let J := traced E r
  have edges (i) := rim.edge d.geo.triangular i
  obtain ⟨l,w,f⟩ := complete_rim rim.dist edges ok
  have side (i : Fin 7) : J.Adj (r i) (r (i + 1)) :=
    .inr ⟨(edges i).ne,i,.inl ⟨rfl,rfl⟩⟩
  obtain ⟨v,u,c,i,h,one⟩ := Heptagon.three (cut.under rim m).traced f side e
  have path : Vertex.Route E p v := w.trans (Vertex.restrict (G := E) (H := J)
    id (fun _ _ g => .inl g) f u)
  refine ⟨i,h,_,path.trans (isolated m v c),fill_free
    (reopen (Finset.subset_insert (r i) _) (Vertex.route_proper ok path)) c ?_⟩
  intro j out edge eq
  obtain ⟨k,rfl⟩ := rim.covers edge
  exact out (Finset.mem_insert.mpr (.inl (congrArg r (one k eq))))

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads
