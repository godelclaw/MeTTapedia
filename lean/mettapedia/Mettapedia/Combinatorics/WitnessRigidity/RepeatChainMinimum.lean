import Mettapedia.Combinatorics.WitnessRigidity.RepeatChainCore

/-!
# The minimal universal chains under deletion are exactly the shortest ones
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RepeatChain
open Finset
open scoped Classical

variable {A : Type*}

noncomputable section

variable {s t : List A}

theorem gap.restrict {x y : A} (g : gap s x y) (sub : List.Sublist t s) :
    gap t x y := by
  obtain ⟨u,v,rfl,l,r⟩ := g
  obtain ⟨w,z,e,sw,sz⟩ := List.sublist_append_iff.mp sub
  exact ⟨w,z,e,fun h => l (sz.subset h),fun h => r (sw.subset h)⟩

theorem universal.expand (w : universal t) (sub : List.Sublist t s) : universal s := by
  intro o
  obtain ⟨c,n,f⟩ := criterion.mp (w o)
  have hc : covers s := fun i => sub.subset (c i)
  apply criterion.mpr
  refine ⟨hc,fun e => n (List.eq_nil_of_sublist_nil (e ▸ sub)),fun h => ?_⟩
  obtain ⟨b,hb⟩ := f h
  refine ⟨b,(before_iff hc).mpr ?_⟩
  rintro ⟨x,y,g,hx,hy⟩
  exact (g.restrict sub).blocks hx hy hb

variable [Fintype A]

theorem core.valid (h : core s) : universal s := by
  obtain ⟨a,i,u,v,rfl,n,t⟩ := h
  apply pivot.universal
  refine ⟨a,i,u,v,rfl,n,?_,?_⟩
  · rcases t with ⟨l,_⟩|⟨_,r⟩
    · exact List.mem_append_left _ ((l.2 a).mpr (mem_side.mpr n.symm))
    exact List.mem_append_right _ (List.mem_cons_of_mem _ ((r.2 a).mpr (mem_side.mpr n.symm)))
  intro j na ni
  rcases t with ⟨l,r⟩|⟨l,r⟩ <;> simp [l.2,r.2,mem_side,mem_both,na,ni]

theorem core.size (h : core s) : s.length = 2 * Fintype.card A - 2 := by
  obtain ⟨a,i,u,v,rfl,n,t⟩ := h
  have one : #(side i) = Fintype.card A - 1 := by
    rw [side,card_erase_of_mem (mem_univ i),card_univ]
  have two : #(both i a) = Fintype.card A - 1 - 1 := by
    rw [both,card_erase_of_mem (mem_side.mpr n.symm),one]
  have low : 1 < #(univ : Finset A) :=
    one_lt_card.mpr ⟨i,mem_univ _,a,mem_univ _,n⟩
  rw [card_univ] at low
  rcases t with ⟨l,r⟩|⟨l,r⟩ <;>
    rw [List.length_append,List.length_cons,l.size,r.size,one,two] <;> omega

theorem core_iff (k : 4 ≤ Fintype.card A) :
    universal s ↔ ∃ t, List.Sublist t s ∧ core t :=
  ⟨fun h => ((characterization k).mp h).extract_core,
    fun ⟨_,sub,c⟩ => c.valid.expand sub⟩

theorem lower (k : 4 ≤ Fintype.card A) (w : universal s) :
    2 * Fintype.card A - 2 ≤ s.length := by
  obtain ⟨t,sub,c⟩ := (core_iff k).mp w
  exact c.size ▸ sub.length_le

theorem optimal (k : 4 ≤ Fintype.card A) :
    core s ↔ universal s ∧ s.length = 2 * Fintype.card A - 2 := by
  refine ⟨fun c => ⟨c.valid,c.size⟩,fun ⟨w,e⟩ => ?_⟩
  obtain ⟨t,sub,c⟩ := (core_iff k).mp w
  exact sub.eq_of_length (c.size.trans e.symm) ▸ c

theorem deletion (k : 4 ≤ Fintype.card A) :
    core s ↔ universal s ∧ ∀ t, List.Sublist t s → universal t → t = s := by
  constructor
  · intro c
    refine ⟨c.valid,fun t sub w => sub.eq_of_length ?_⟩
    exact le_antisymm sub.length_le (by rw [c.size]; exact lower k w)
  rintro ⟨w,m⟩
  obtain ⟨t,sub,c⟩ := (core_iff k).mp w
  exact m t sub c.valid ▸ c

end

end Mettapedia.Combinatorics.WitnessRigidity.RepeatChain
