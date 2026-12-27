import Mettapedia.Combinatorics.WitnessRigidity.ListObstructionCircuits

/-!
# Three internally disjoint paths force either agreement or a fixed colour
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ListObstruction
open Finset DynamicCover Profile MenuForce ForestCut CycleLists DistinctGraph
open scoped Classical

variable {V : Type*} {E : V → V → Prop} {p q r t : List V} {u v w : V}
variable {x y z : V → Colour} {a b c d : Colour}

def Agree (a b c : Colour) := a ≠ c → b ≠ c → a = b

theorem Seg.even (h : Seg E u p v) (ev : (u::p).length % 2 = 0) (c : Colour) :
    Ensure E p (fun y => Agree (y u) (y v) c) :=
  ⟨fun _ => c, fun _ good ok eu ev' => (h.alternate good ok eu ev').mp ev⟩

theorem Seg.odd (h : Seg E u p v) (odd : (u::p).length % 2 ≠ 0) :
    Ensure E p (fun y => y u ≠ 0 → y v ≠ 0 → y u ≠ y v) :=
  ⟨fun _ => 0, fun _ good ok eu ev e => odd ((h.alternate good ok eu ev).mpr e)⟩

theorem forced (a b : Colour) : ((a ≠ 0 → b ≠ 0 → a ≠ b) ∧ (a = 1 → b ≠ 2)) ∧
    (a = 2 → b ≠ 1) → b ≠ 0 → a ≠ 1 ∧ a ≠ 2 := by decide +revert

theorem equal (a b : Colour) : (Agree a b 0 ∧ Agree a b 1) ∧ Agree a b 2 → a = b := by
  unfold Agree
  decide +revert

variable [Fintype V] (full : Exact E univ)

include full

theorem theta (h : Seg E u p v) (k : Seg E u q v) (l : Seg E u r v)
    (hq : q ≠ []) (hr : r ≠ []) (nd : (u::v::(p++q++r)).Nodup) : False := by
  obtain ⟨hu,vs⟩ := List.nodup_cons.mp nd
  obtain ⟨hv,good⟩ := List.nodup_cons.mp vs
  obtain ⟨both,nr,pr⟩ := nodup_join.mp good
  obtain ⟨_,nq,pq⟩ := nodup_join.mp both
  obtain ⟨y,legal,bin⟩ := two full
  have ep := parity legal bin u v h
  have eq := parity legal bin u v k
  have er := parity legal bin u v l
  by_cases e : y u = y v
  · have one := (h.even (ep.mpr e) 0).join (k.even (eq.mpr e) 1) pq
    have all := one.join (l.even (er.mpr e) 2) pr
    have fresh := not_or.mp (mt List.mem_cons.mpr hu)
    exact tied full fresh.1 fresh.2 hv (all.implies fun _ => equal _ _)
  have length (s : List V) (ne : s ≠ []) (odd : (u::s).length % 2 = 0 ↔ y u = y v) :
      2 ≤ s.length := by
    have := List.length_pos_iff.mpr ne
    have neg := mt odd.mp e
    simp only [List.length_cons] at neg
    omega
  have one := (h.odd (mt ep.mp e)).join (k.any nq (length q hq eq) 1 2).rule pq
  have all := (one.join (l.any nr (length r hr er) 2 1).rule pr).exclude hv 0
  exact clash full hu (all.implies fun _ proof => forced _ _ proof.1 proof.2)

end Mettapedia.Combinatorics.WitnessRigidity.ListObstruction
