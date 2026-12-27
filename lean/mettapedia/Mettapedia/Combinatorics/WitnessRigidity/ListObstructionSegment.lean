import Mettapedia.Combinatorics.WitnessRigidity.DistinctGraphRows

/-!
# Forbidding a pair of boundary colours on a path
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ListObstruction
open Finset DynamicCover Profile MenuForce ForestCut CycleLists DistinctGraph
open scoped Classical

variable {V : Type*} {E : V → V → Prop} {p q r t : List V} {u v w : V}
variable {x y z : V → Colour} {a b c d : Colour}

def Seg (E : V → V → Prop) (u : V) (p : List V) (v : V) :=
  ((u::p)++[v]).IsChain E

def Allows (x : V → Colour) (p : List V) (y : V → Colour) :=
  ∀ i ∈ p, y i ≠ x i

def Bars (E : V → V → Prop) (u : V) (p : List V) (v : V) (a b : Colour) :=
  ∃ x, ∀ y, Proper E y → Allows x p y → y u = a → y v ≠ b

theorem Seg.reverse (sym : Std.Symm E) (h : Seg E u p v) : Seg E v p.reverse u := by
  have g : ((u::p)++[v]).reverse.IsChain E :=
    List.isChain_reverse.mpr ((show ((u::p)++[v]).IsChain E from h).imp
      fun _ _ e => sym.symm _ _ e)
  simpa [Seg] using g

theorem Seg.blank (h : Seg E u [] v) : Bars E u [] v a a :=
  ⟨fun _ => 0,fun _ hy _ hu => (hy _ _ (List.isChain_cons_cons.mp h).1).symm.trans_eq hu⟩

theorem induce (a b : Colour) (ne : a ≠ b) : ∃ c, ∀ d : Colour, a ≠ d → d ≠ c → d = b := by
  decide +revert

theorem Bars.step (edge : E u w) (fresh : w ∉ p) (h : Bars E w p v c b)
    (diff : a ≠ c) : Bars E u (w::p) v a b := by
  obtain ⟨x,ok⟩ := h
  obtain ⟨d,hd⟩ := induce a c diff
  refine ⟨Function.update x w d,?_⟩
  intro y hy allow hu
  refine ok y hy (fun i hi => ?_) (hd _ ?_ ?_)
  · have ne : i ≠ w := fun e => fresh (e ▸ hi)
    simpa [Function.update_of_ne ne] using allow i (List.mem_cons_of_mem _ hi)
  · rw [← hu]
    exact hy u w edge
  simpa using allow w List.mem_cons_self

theorem Seg.some (h : Seg E u p v) (nd : p.Nodup) (a : Colour) :
    ∃ b, Bars E u p v a b := by
  induction p generalizing u a with
  | nil => exact ⟨a,h.blank⟩
  | cons w p ih =>
    obtain ⟨edge,path⟩ := List.isChain_cons_cons.mp h
    obtain ⟨c,_,diff⟩ := third a a
    obtain ⟨b,hb⟩ := ih path (List.nodup_cons.mp nd).2 c
    exact ⟨b,hb.step edge (List.nodup_cons.mp nd).1 diff⟩

theorem Seg.any (h : Seg E u p v) (nd : p.Nodup) (len : 2 ≤ p.length) (a b : Colour) :
    Bars E u p v a b := by
  induction p generalizing u a with
  | nil => simp at len
  | cons w p ih =>
    obtain ⟨edge,path⟩ := List.isChain_cons_cons.mp h
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    obtain ⟨c,hc,diff⟩ := third b a
    apply Bars.step edge fresh _ diff
    cases p with
    | nil => simp at len
    | cons i l =>
      cases l with
      | nil =>
        obtain ⟨e,g⟩ := List.isChain_cons_cons.mp path
        exact Bars.step e (by simp) (Seg.blank g) hc
      | cons j l => exact ih path rest (by simp) c

end Mettapedia.Combinatorics.WitnessRigidity.ListObstruction
