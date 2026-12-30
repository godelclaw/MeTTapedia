import MettapediaFourColor.LocalPortTrinityTally
import MettapediaFourColor.LocalPortPalette
import MettapediaFourColor.LocalPortDuplexWords

/-!
# Balance for any union of exterior Kempe classes
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Trinity
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
noncomputable section

attribute [local instance] Classical.propDecidable
open Port.Wheel (naming relabel)
variable {V : Type} {H : SimpleGraph V} {r : Fin 7 → V} {P : (V → Ink) → Prop}

theorem tally_perm (f : Ink → Ink) (inj : Function.Injective f) (w : Rim) :
    tally (f ∘ w) = tally w := by
  let e := Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩
  rw [tally_eq,tally_eq]
  symm
  refine Fintype.sum_equiv e _ _ fun x => Fintype.sum_equiv e _ _ fun y =>
    Fintype.sum_equiv e _ _ fun z => ?_
  have h : raw (f ∘ w) (f x) (f y) = f ∘ raw w x y := by
    funext j
    fin_cases j <;> rfl
  change (if base w x y z then diff (raw w x y) else 0) =
    (if base (f ∘ w) (f x) (f y) (f z) then diff (raw (f ∘ w) (f x) (f y)) else 0)
  simp only [base,h,diff,Six.entry,Vertex.Tally.Duplex.formula,Function.comp_apply,ne_eq,
    inj.eq_iff]

variable [Fintype V] [DecidableEq V]

def weight (disk : PlanarCuts H r) (s : Stable H P) : Measure 7 where
  mass := visits H P r
  part := fun a w m => (bucket H P a r w m).card
  proper := by
    intro w h
    obtain ⟨p,hp⟩ := Finset.card_pos.mp h
    obtain ⟨ok,rfl⟩ := Finset.mem_filter.mp hp
    exact fun i => (Finset.mem_filter.mp ok).2.1 (disk.rim i)
  supports := fun h => supported h
  total := fun w a => disk.partition _ w a
  equal := fun nz yes => disk.balanced s nz yes

theorem named (disk : PlanarCuts H r) (s : Stable H P)
    (avoid : ∀ p ∈ slice H P, ¬fill (p ∘ r)) :
    ∑ p ∈ slice H P, score (p ∘ r) = 0 := by
  have h := equal (b := weight disk s) (by
    intro w pos
    obtain ⟨p,hp⟩ := Finset.card_pos.mp pos
    obtain ⟨ok,rfl⟩ := Finset.mem_filter.mp hp
    exact avoid p ok)
  have read (u : Rim) : ∑ p ∈ slice H P, flag (p ∘ r) u = ((weight disk s).mass u : ℤ) := by
    simp only [flag,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    rfl
  simp only [score,Finset.sum_sub_distrib,Finset.sum_add_distrib,read,sub_eq_zero]
  exact_mod_cast h

private theorem names : ∀ a b c : Ink,
    (∀ i j, relabel a b c i = relabel a b c j ↔ i = j) ∧
    relabel a b c a = 0 ∧
    (a ≠ b → relabel a b c b = A) ∧ (a ≠ c → b ≠ c → a ≠ b → relabel a b c c = B) := by
  decide +kernel

abbrev key (w : Rim) := (w 0, w 1, w 2)

private theorem silent {w : Rim} (other : key w ≠ (0, A, B)) : score w = 0 := by
  have h (u : Rim) (e : key u = (0, A, B)) : flag w u = 0 :=
    ite_eq_right (fun (k : w = u) => other ((congrArg key k).trans e))
  unfold score
  rw [h _ rfl,h _ rfl,h _ rfl,h _ rfl,h _ rfl,h _ rfl]
  rfl

set_option maxHeartbeats 600000 in
-- Relabelling each of the three coordinates also relabels the whole field.
theorem balance (disk : PlanarCuts H r) (s : Stable H P)
    (avoid : ∀ p ∈ slice H P, ¬fill (p ∘ r)) :
    ∑ p ∈ slice H P, tally (p ∘ r) = 0 := by
  let S := slice H P
  have proper (p) (hp : p ∈ S) : RimWord.Proper (p ∘ r) :=
    fun i => (Finset.mem_filter.mp hp).2.1 (disk.rim i)
  rw [← Finset.sum_fiberwise S (fun p => key (p ∘ r)) (fun p => tally (p ∘ r))]
  apply Finset.sum_eq_zero
  rintro ⟨a,b,c⟩ _
  let f := relabel a b c
  obtain ⟨eq,af,bf,cf⟩ := names a b c
  have inj : Function.Injective f := fun _ _ h => (eq _ _).mp h
  let F : (V → Ink) → V → Ink := fun p => f ∘ p
  have lift : Function.Injective F := fun _ _ k => funext fun v => inj (congrFun k v)
  have ok (p) (hp : p ∈ S) : F p ∈ S := by
    obtain ⟨g,u⟩ := (Finset.mem_filter.mp hp).2
    have e := naming g a b c
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Vertex.route_proper g e,(s g e).mpr u⟩
  have covers : S.image F = S :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr ok)
      (Finset.card_image_of_injective S lift).symm.le
  rw [Finset.sum_filter]
  by_cases distinct : a ≠ b ∧ b ≠ c ∧ a ≠ c
  · have eqn : ∑ p ∈ S, score (F p ∘ r) = 0 := by
      rw [← Finset.sum_image (f := fun p => score (p ∘ r)) lift.injOn,covers]
      exact named disk s avoid
    refine Eq.trans (Finset.sum_congr rfl fun p hp => ?_) eqn
    split_ifs with k
    · obtain ⟨x,y,z⟩ := Prod.mk.inj k |>.imp_right Prod.mk.inj
      rw [← tally_perm f inj]
      exact score_eq _ (proper _ (ok p hp)) (avoid _ (ok p hp))
        ((congrArg f x).trans af) ((congrArg f y).trans (bf distinct.1))
        ((congrArg f z).trans (cf distinct.2.2 distinct.2.1 distinct.1))
    symm
    apply silent
    intro e
    obtain ⟨x,y,z⟩ := Prod.mk.inj e |>.imp_right Prod.mk.inj
    exact k (Prod.ext (inj (x.trans af.symm)) (Prod.ext
      (inj (y.trans (bf distinct.1).symm))
      (inj (z.trans (cf distinct.2.2 distinct.2.1 distinct.1).symm))))
  apply Finset.sum_eq_zero
  intro p hp
  split_ifs with k
  · obtain ⟨x,y,z⟩ := Prod.mk.inj k |>.imp_right Prod.mk.inj
    have ab : a ≠ b := fun t => proper p hp 0 (x.trans (t.trans y.symm))
    have bc : b ≠ c := fun t => proper p hp 1 (y.trans (t.trans z.symm))
    have ac : c = a := Classical.byContradiction fun g => distinct ⟨ab,bc,Ne.symm g⟩
    rw [← tally_perm f inj]
    exact zero_eq _ (proper _ (ok p hp)) (avoid _ (ok p hp))
      ((congrArg f x).trans af) ((congrArg f y).trans (bf ab))
      ((congrArg f (z.trans ac)).trans af)
  rfl

end
end FourColor.Augment.Local.Port.Dual.Moment.Trinity
