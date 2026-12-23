import MettapediaFourColor.LocalPortTiePatch
import MettapediaFourColor.LocalPortReflect

/-!
# Opening the hinge with all exterior edges checked

After the joint contraction the hinge sees at most two surviving
colours. Avoid both and the hub colour. The Kempe route begins
only after this step, on the full exterior with three petals retained.
-/
namespace FourColor.Augment.Local.Port.Wheel.Fan.Tie
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Dual RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {n : ℕ} {V : Type} {G : SimpleGraph V} {x : V} {P Y : Index n → V}
namespace Row

variable (b : Row G x P Y) {p : V → Ink}
  (J : Region.Joint G (mainPart x P Y) (tiePart P Y) p)
local notation "H" => Moment.erase G (cut x P)
local notation "U" => P (hinge n)
local notation "M" => P (tip n)
local notation "L" => P (root n)
variable (skin : Thin G x P Y (hinge n))
include b J skin

theorem reopen :
    ∃ q, Vertex.Proper H q ∧ (∀ v, v ≠ U → q v = p v) ∧ q U ≠ p x := by
  obtain ⟨r,hx,hb,hy⟩ := fresh (p x) (p M) (p (Y (tip n)))
  let q (v) := if v = U then r else p v
  have paint (v) (l : v ≠ U) : q v = p v := ite_eq_right l
  have atU : q U = r := ite_eq_left rfl
  have edge {v} (e : (H).Adj U v) : q U ≠ q v := by
    rw [atU,paint _ e.2.2.symm.ne]
    rcases b.contacts (i := hinge n) (by simp [hinge]) skin e.2.2 e.2.1 with f|f|f|⟨g,_⟩
    · rw [f,J.right _ (.inr (.inr rfl)) _ (.inr (.inl rfl))]
      exact hb
    · rwa [f,turnTip]
    · rwa [f,turnTip]
    have := congrArg Fin.val g
    simp [hinge] at this
  refine ⟨q,?_,paint,by rwa [atU]⟩
  intro v w e
  by_cases a : v = U
  · subst v
    exact edge e
  by_cases c : w = U
  · subst w
    exact (edge e.symm).symm
  rw [paint v a,paint w c]
  apply J.edge e.2.2
  · rintro (off|⟨i,hi,oi,rfl⟩) (far|⟨j,hj,oj,rfl⟩)
    · exact e.1 off
    · exact e.1 off
    · exact e.2.1 far
    exact b.upper.spaced _ (.inr ⟨i,hi,oi,rfl⟩) (b.outer _)
      _ (.inr ⟨j,hj,oj,rfl⟩) (b.outer _) e.2.2
  have gap : ¬ G.Adj M (Y (hinge n)) := by
    rw [b.link,tips]
    rintro (h|h) <;> have := congrArg Fin.val h <;> simp [root,tip,hinge] at this
  rintro (eq|rfl|rfl) (eq'|rfl|rfl) <;> first
    | exact a eq
    | exact c eq'
    | exact e.2.2.ne rfl
    | exact gap e.2.2
    | exact gap e.2.2.symm

theorem expose [Finite V] (disk : PlanarCuts H (ring P Y)) :
    ∃ q, Vertex.Proper H q ∧ Tied (q ∘ ring P Y) := by
  obtain ⟨q,ok,paint,diff⟩ := b.reopen J skin
  have ml : M ≠ U := b.petals.ne (by intro h; have := congrArg Fin.val h; simp [tip,hinge] at this)
  have ll : L ≠ U := b.petals.ne (by intro h; have := congrArg Fin.val h; simp [root,hinge] at this)
  have hub (i : Index n) (le : n + 2 ≤ i.val) : p (P i) ≠ p x :=
    J.edge (b.spoke _).symm (fun e => False.elim (b.late le e))
      (fun e k => Set.disjoint_left.mp b.apart (.inl (.inl rfl)) k)
  have lm : p L ≠ p M := by
    have e := b.next (tip n)
    rw [tips] at e
    apply J.edge e.symm (fun f => False.elim (b.late (by simp [root]) f))
    rintro (eq|eq|eq)
    · exact False.elim (ll eq)
    · have h := congrArg Fin.val (b.petals eq)
      simp [root,tip] at h
    exact False.elim (b.away eq.symm)
  obtain ⟨zero,one,two,inj⟩ := labels _ _ _ (hub (root n) (by simp [root]))
    (hub (tip n) (by simp [tip])) lm
  let f := relabel (p x) (p L) (p M)
  have path := naming ok (p x) (p L) (p M)
  have side (v) (a : q v ≠ p x) (c : q v ≠ p M) : Side (f (q v)) := by
    apply (by decide +kernel : ∀ t, t ≠ 0 → t ≠ Crown.ink 2 → Side t)
    · rw [← zero]
      exact mt (inj _ _).mp a
    rw [← two]
    exact mt (inj _ _).mp c
  have tie : q (Y (hinge n)) = p M :=
    (paint _ b.away).trans (J.right _ (.inr (.inr rfl)) _ (.inr (.inl rfl)))
  let i : Index n := ⟨n + 1,by omega⟩
  have inside : P i ∈ mainPart x P Y := .inl (.inr ⟨i,by simp [i],rfl⟩)
  refine ⟨f ∘ q,Vertex.route_proper ok path,?_,?_,?_,?_,?_,?_⟩
  · intro l le o
    rw [see,Function.comp_apply,early _ _ _ (by omega),Function.comp_apply,paint _ b.away]
    have val : (l : Index n).val = l := Nat.mod_eq_of_lt (by omega)
    rw [J.left _ (.inr ⟨l,by rw [val]; exact le,by rw [val]; exact o,rfl⟩) _ (.inl (.inl rfl))]
    exact zero
  · rw [see,Function.comp_apply,early _ _ _ (by omega)]
    have eq : ((n + 1 : ℕ) : Index n) = i := Fin.ext (Nat.mod_eq_of_lt (by omega))
    rw [eq]
    apply side
    · rw [paint _ b.away]
      rw [← J.left _ inside _ (.inl (.inl rfl))]
      exact J.edge ((b.link i i).mpr (.inr rfl)).symm
        (fun a => False.elim (b.kept (by simp [i]) a))
        (fun _ k => Set.disjoint_left.mp b.apart inside k)
    rw [← tie]
    have e := disk.rim (slot n (n + 1))
    rw [step,early _ _ _ (by omega),early _ _ _ (by omega),eq,
      show ((n + 1 + 1 : ℕ) : Index n) = hinge n from
        Fin.ext (Nat.mod_eq_of_lt (by omega))] at e
    exact ok e
  · rw [see,Function.comp_apply,early _ _ _ (by omega)]
    have eq : ((n + 2 : ℕ) : Index n) = hinge n :=
      Fin.ext (Nat.mod_eq_of_lt (by omega))
    rw [eq,Function.comp_apply,tie]
    exact two
  · rw [see,Function.comp_apply,atR]
    apply side _ diff
    rw [← paint _ ml]
    exact ok ⟨b.spokeOff le_rfl,b.spokeOff (by simp [tip]),by rw [← turnTip]; exact b.next _⟩
  · rw [see,Function.comp_apply,atB,Function.comp_apply,paint _ ml]
    exact two
  rw [see,Function.comp_apply,atL,Function.comp_apply,paint _ ll]
  exact one

end Row
end
end FourColor.Augment.Local.Port.Wheel.Fan.Tie
