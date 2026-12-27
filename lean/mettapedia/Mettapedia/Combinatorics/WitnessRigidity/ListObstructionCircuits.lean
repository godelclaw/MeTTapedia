import Mettapedia.Combinatorics.WitnessRigidity.ListObstructionDuplicate

/-!
# Two cycles meeting in a vertex or joined by a path
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ListObstruction
open Finset DynamicCover Profile MenuForce ForestCut CycleLists DistinctGraph
open scoped Classical

variable {V : Type*} {E : V → V → Prop} {p q r t : List V} {u v w : V}
variable {x y z : V → Colour} {a b c d : Colour}

theorem nodup_join : (p++q).Nodup ↔ p.Nodup ∧ q.Nodup ∧ List.Disjoint p q := by
  rw [List.nodup_append]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h i hp hq => h i hp i hq rfl,fun h i hi j hj eq => h hi (eq.symm ▸ hj)⟩

variable [Fintype V] (full : Exact E univ)

include full

theorem figure (left : Seg E u p u) (right : Seg E u q u)
    (lp : 2 ≤ p.length) (lq : 2 ≤ q.length) (nd : (u::(p++q)).Nodup) : False := by
  obtain ⟨fresh,good⟩ := List.nodup_cons.mp nd
  obtain ⟨np,nq,pq⟩ := nodup_join.mp good
  exact clash full fresh ((left.any np lp 1 1).forbid.join (right.any nq lq 2 2).forbid pq)

theorem bridge (left : Seg E u p u) (middle : Seg E u q v) (right : Seg E v r v)
    (lp : 2 ≤ p.length) (lr : 2 ≤ r.length) (nd : (u::v::(p++q++r)).Nodup) : False := by
  obtain ⟨hu,vs⟩ := List.nodup_cons.mp nd
  obtain ⟨hv,good⟩ := List.nodup_cons.mp vs
  obtain ⟨both,nr,pr⟩ := nodup_join.mp good
  obtain ⟨np,nq,pq⟩ := nodup_join.mp both
  obtain ⟨b,banned⟩ := middle.some nq 2
  obtain ⟨c,bc,_⟩ := third b b
  obtain ⟨d,cd,bd⟩ := third c b
  have one := (left.any np lp 1 1).forbid.join banned.rule pq
  have all := (one.join (right.any nr lr c c).forbid pr).exclude hv d
  apply clash full hu
  apply all.implies
  rintro y ⟨⟨⟨h,deny⟩,hc⟩,hd⟩
  exact ⟨h,fun e => deny e (remaining bc.symm bd hc.symm hd.symm cd.symm)⟩

end Mettapedia.Combinatorics.WitnessRigidity.ListObstruction
