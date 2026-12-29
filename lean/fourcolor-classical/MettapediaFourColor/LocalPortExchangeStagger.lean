import MettapediaFourColor.LocalPortChamberCross
import MettapediaFourColor.LocalPortPalette

/-!
# Two identical triples on the outside of an adjacent pair
-/
namespace FourColor.Augment.Local.Port.Vertex.Exchange
open SimpleGraph Mettapedia.GraphTheory.FourColor Relation
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

namespace Star
open Port.Dual Dual.Moment Wheel

set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

namespace Double
variable {W : Type} {p q : W → Ink} {x y i j : W} {a b c : Ink}

open RimWord Chamber
open Crown (ink)

def doubleWord : Word 6 := ![0,ink 1,ink 2,0,ink 1,ink 2]

def Triples (w : Word 6) := w 3 = w 0 ∧ w 4 = w 1 ∧ w 5 = w 2

private theorem fixed :
    ∀ x y z t : Ink, let w : Word 6 := ![0,(0,1),x,y,z,t]
    RimWord.Proper w → ¬ Fill w → Six.signature w = signatures 5 → Triples w := by
  unfold Triples
  decide +kernel

theorem recognize {w : Word 6} (ok : RimWord.Proper w) (all : ¬ Fill w)
    (pat : Six.signature w = signatures 5) : Triples w := by
  refine Chamber.reduce (fun v => Six.signature v = signatures 5 →
    Triples v) ?_ ?_ ok all pat
  · intro x y v ih h
    have r := Chamber.fixed_entry (w := v) x y 5
    have k : Six.signature (fix x y ∘ v) = signatures 5 := by
      by_contra bad
      simp [Chamber.entry,h,bad] at r
    simpa only [Triples,Function.comp_apply,(fix_inj _ _).eq_iff] using ih k
  exact fixed

theorem stagger [Finite W] {H : SimpleGraph W} {z : Fin 6 → W} (sep : Divides H z)
    (ok : Vertex.Proper H p) (e : ∀ i, H.Adj (z i) (z (i + 1)))
    (no : ∀ q, Vertex.Route H p q → ¬Fill (q ∘ z)) :
    ∃ q, Vertex.Route H p q ∧ q ∘ z = doubleWord := by
  let := Fintype.ofFinite W
  let S := Finset.univ.filter (Vertex.Route H p)
  have path {q} (h : q ∈ S) : Vertex.Route H p q := (Finset.mem_filter.mp h).2
  have cl : Closed H S := ⟨fun _ h => Vertex.route_proper ok (path h),
    fun _ h _ s => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(path h).tail s⟩⟩
  have rim (q) (h : q ∈ S) : RimWord.Proper (q ∘ z) := fun j => cl.good q h (e j)
  have ne : S.Nonempty := ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,.refl⟩⟩
  obtain ⟨t,n,eq⟩ := rigid sep cl rim (fun q h => no q (path h))
  have card := Finset.card_pos.mpr ne
  have yes : 0 < frequency S z 5 := by
    rw [eq]
    change 0 < t
    omega
  obtain ⟨q,h,s⟩ := witness yes
  obtain ⟨t0,t1,t2⟩ := recognize (rim q h) (no q (path h)) s
  have h0 := cl.good q h (e 0)
  rw [zero_add] at h0
  have h1 : q (z 1) ≠ q (z 2) := cl.good q h (e 1)
  have h2 : q (z 2) ≠ q (z 3) := cl.good q h (e 2)
  change q (z 3) = q (z 0) at t0
  change q (z 4) = q (z 1) at t1
  change q (z 5) = q (z 2) at t2
  rw [t0] at h2
  obtain ⟨u,v,w,_⟩ := Wheel.labels (q (z 0)) (q (z 1)) (q (z 2)) h0.symm h2 h1
  refine ⟨_,(path h).trans (Wheel.naming (cl.good _ h) (q (z 0)) (q (z 1)) (q (z 2))),?_⟩
  funext j
  simp only [Function.comp_apply]
  fin_cases j
  · exact u
  · exact v
  · exact w
  · exact (congrArg (relabel (q (z 0)) (q (z 1)) (q (z 2))) t0).trans u
  · exact (congrArg (relabel (q (z 0)) (q (z 1)) (q (z 2))) t1).trans v
  exact (congrArg (relabel (q (z 0)) (q (z 1)) (q (z 2))) t2).trans w

end Double

end Star

end
end FourColor.Augment.Local.Port.Vertex.Exchange
