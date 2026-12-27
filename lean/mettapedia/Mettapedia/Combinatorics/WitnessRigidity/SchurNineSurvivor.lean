import Mettapedia.Combinatorics.WitnessRigidity.SchurNineChoice

/-!
# Five survivors can link every ordinary direction to any chosen outsider
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C D E H S T U : Code I} {x y z f g w v l r : I → ℚ}
variable {s t u : Finset I} {i j k o : I}
variable [Fintype I]

theorem Nine.survivors (n : Nine A o s) (h : Aligned A B) (b : Shape B o)
    (hk : k ∈ Ordinary o) (hl : i ∈ Ordinary o \ s) :
    ∃ t ⊆ Ordinary o, k ∈ t ∧ i ∈ t ∧ t.card = 5 ∧ Detect (A*B) (Ordinary o \ t) o := by
  obtain ⟨j,hj,m,hm,d,nj,nm⟩ := n.avoid hk
  obtain ⟨p,hp,q,hq,pq,kp,kq,ip,iq⟩ := n.others k i
  have js := n.contains hj
  have ms := n.contains hm
  let r := Cell A j ∪ Cell A m
  have rs : r ⊆ s := union_subset js ms
  have e : r.card = 6 := by
    unfold r
    rw [card_union_of_disjoint d,n.triple hj,n.triple hm]
  have no (x) (hx : x ∈ Ordinary o \ s) : x ∉ r := fun z => (mem_sdiff.mp hx).2 (rs z)
  have ko : k ∉ r := fun z => (mem_union.mp z).elim nj nm
  let u := insert p (insert q r)
  have size : u.card = 8 := by
    unfold u
    rw [card_insert_of_notMem (by simp [pq,no _ hp]),card_insert_of_notMem (no _ hq),e]
  have sub : u ⊆ Ordinary o :=
    insert_subset (mem_sdiff.mp hp).1 (insert_subset (mem_sdiff.mp hq).1 (rs.trans n.sub))
  have g := (n.transfer h b).cross hm hq
  rw [← h.cells] at g
  have z : Detect (A*B) u o := by
    apply ((n.cross hj hp).mul g).shrink
    unfold u r
    intro x hx
    simp only [mem_insert,mem_union] at hx ⊢
    tauto
  refine ⟨Ordinary o \ u,sdiff_subset,mem_sdiff.mpr ⟨hk,by simp [u,kp,kq,ko]⟩,
    mem_sdiff.mpr ⟨(mem_sdiff.mp hl).1,by simp [u,ip,iq,no i hl]⟩,?_,?_⟩
  · rw [card_sdiff_of_subset sub,n.total,size]
  exact z.shrink fun _ m => by_contra fun ne =>
    (mem_sdiff.mp m).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp m).1,ne⟩)

theorem Nine.impossible (n : Nine A o s) (h : Aligned A B) (b : Shape B o)
    (c : Shape C o) (d : Letter D o) (e : Letter E o)
    (ne : w o ≠ 0) (rel : Orth w univ (A*B) (C*(D*E))) : False := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (Ordinary o \ s).card by rw [n.outside]; decide)
  obtain ⟨v,a⟩ := c.chart
  obtain ⟨k,hk,diff⟩ := c.out a i
  obtain ⟨t,st,kt,it,size,det⟩ := n.survivors h b hk hi
  exact diff (a.low st (contract_three c.toLetter d e ne rel st det size) it kt)

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
