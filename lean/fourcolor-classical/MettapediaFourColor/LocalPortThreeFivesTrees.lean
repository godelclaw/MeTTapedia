import MettapediaFourColor.LocalPortThreeFivesSize

/-!
# The twelve connected subgraphs forced by rigidity
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Ternary
namespace ThreeFives
open EvenWheelBoundaryReading

variable {W : Type} {H : SimpleGraph W} {z : Fin 6 → W} {p q : W → Ink}
  {a b : Ink} {i j k : Fin 6}

open Vertex


attribute [local instance] Classical.propDecidable
variable {S : Finset W}

def takePair (S : Finset W) (p : W → Ink) (a b : Ink) :=
  S.filter fun x => p x = a ∨ p x = b

abbrev Paid (H : SimpleGraph W) (T : Finset W) :=
  2 * T.card ≤ (arcs H T).card + 2

theorem pay {r : W} (h : Rigid H z S p) (e : r ∈ S) (start : q r = a)
    (link : ∀ v ∈ S, q v = a ∨ q v = b → (chains H q (a + b)).Reachable v r) :
    Paid H (takePair S q a b) := by
  refine connected_size (Finset.mem_filter.mpr ⟨e, Or.inl start⟩) (chains H q (a + b))
    (fun _ _ l => l.1) ?_ (fun x m => (link x (Finset.mem_filter.mp m).1
      (Finset.mem_filter.mp m).2).symm)
  intro x y m edge
  exact Finset.mem_filter.mpr ⟨h.ends edge.1.symm,
    (show ∀ x y a b : Ink, x = a ∨ x = b → x+y = a+b → y = a ∨ y = b
      by decide +kernel) _ _ _ _ (Finset.mem_filter.mp m).2 edge.2⟩

theorem Rigid.odd_pair (h : Rigid H z S p) (ring : ∀ i, H.Adj (z i) (z (i + 1)))
    (d : Ink) (other : d ≠ one) : Paid H (takePair S p one d) := by
  have mid : p (z 1) = one := at_mid h.toWatch (by decide)
  refine pay h (h.rim 1) mid ?_
  intro v m hv
  have nz : one+d ≠ 0 := (show ∀ d : Ink, d ≠ one → one+d ≠ 0 by decide +kernel) _ other
  have pair : p v = stripe 1 ∨ p v = stripe 1 + (one+d) := by
    rwa [show stripe 1 = one from rfl,← add_assoc,show one+one = 0 by decide,zero_add]
  obtain ⟨t,c⟩ := hit_rim h m nz 1 pair
  refine c.trans ?_
  by_cases zero : d = 0
  · subst d
    rw [add_zero]
    have line (k) : (chains H p one).Adj (z k) (z (k+1)) :=
      ⟨ring k,by
        rw [show p (z k) = stripe k from congrFun h.initial _,
          show p (z (k+1)) = stripe (k+1) from congrFun h.initial _]
        exact (show ∀ k, stripe k + stripe (k+1) = one by decide +kernel) k⟩
    have r0 := (line 0).reachable
    have r2 := (line 1).symm.reachable
    have r3 := (line 2).symm.reachable.trans r2
    have r4 := (line 3).symm.reachable.trans r3
    have r5 := (line 4).symm.reachable.trans r4
    fin_cases t
    · exact r0
    · exact Reachable.rfl
    · exact r2
    · exact r3
    · exact r4
    · exact r5
  have col := two_colours c
  rw [show p (z t) = stripe t from congrFun h.initial _] at col
  have ht := (show ∀ t d x, d ≠ one → d ≠ 0 → x = one ∨ x = d →
      stripe t = x ∨ stripe t = x + (one + d) → Mid t
      by decide +kernel) t d _ other zero hv col
  have free := (show ∀ d, d ≠ one → d ≠ 0 → Free (one+d) by decide +kernel) d other zero
  exact mids_together h.toWatch free ht (by decide)

theorem Rigid.new_pair (h : Rigid H z S p) (f : Free a) (g : Free b)
    (ab : a ≠ b) (u : Tip i) :
    Paid H (takePair S (Vertex.flip H p a (z i)) 0 b) := by
  obtain ⟨j,w,ij⟩ := (show ∀ i, Tip i → ∃ j, Tip j ∧ i ≠ j by decide +kernel) i u
  have start : Vertex.flip H p a (z i) (z j) = 0 := by
    rw [Vertex.flip,ite_eq_right (tips_apart h.toWatch f u w ij),at_tip h.toWatch w]
  apply pay h (h.rim j) start
  rw [zero_add]
  exact fun _ e pair => h.root e f g ab u w ij pair rfl

end ThreeFives
end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
