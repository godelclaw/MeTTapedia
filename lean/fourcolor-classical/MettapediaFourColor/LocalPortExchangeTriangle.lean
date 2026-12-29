import MettapediaFourColor.LocalPortExchangeRestore

/-!
# An unavoidable revisit on a directed triangle
-/
namespace FourColor.Augment.Local.Port.Vertex.Exchange
open SimpleGraph Mettapedia.GraphTheory.FourColor Relation
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

open Dual.Moment Shift
namespace Turn

variable {W : Type} {G : SimpleGraph W} {p : W → Ink} {m u v w i j : W}
  {a b : Ink} {B C : W → Prop}

variable (d : Contact G p m u v w a b B C)
include d

omit d in
theorem output (i : W) (h : i ≠ m) (k : ¬C i) :
    result p m u v a b B C i = next p u v a b B i := by
  rw [result,untouched (S := (· = m)) h,third,untouched k]

theorem Contact.distinct : u ≠ m ∧ v ≠ m ∧ w ≠ m :=
  ⟨fun h => d.off_gap.1 (.inl h.symm),fun h => d.off_gap.1 (.inr h.symm),
    fun h => d.off_gap.2.1 (h ▸ d.there)⟩

theorem Contact.rotation :
    result p m u v a b B C u = p w ∧ result p m u v a b B C w = p v ∧
    result p m u v a b B C v = p u := by
  obtain ⟨k,l,n⟩ := d.distinct
  have wu : w ≠ u := d.triangle.1.ne.symm
  have wv : w ≠ v := d.triangle.2.1.ne
  have cw (i) (t : B i) : ¬C i := fun h => d.split i h t
  have cv : ¬C v := fun h => d.last_off v h (.inr rfl)
  rw [output _ k (cw _ d.here),output _ n (cw _ d.there),output _ l cv]
  simp only [next,changed d.here,changed d.there,untouched d.apart,d.on_tip,d.on_mate,
    d.side,d.mate,d.tip,zero_add]
  rw [first,untouched (show ¬segment u v w from not_or.mpr ⟨wu,wv⟩),d.side]
  simp [(ink_zero _ _).mpr rfl]

/-- At least one of the three named sites must be changed twice to
attain this destination. Other sites are unrestricted. -/
theorem Contact.must_repeat {K : W → Prop} (hu : K u) (hv : K v) (hw : K w) :
    ¬Plan (erase G (· = m)) p (result p m u v a b B C) K := by
  let R := result p m u v a b B C
  let H := erase G (· = m)
  intro π
  obtain ⟨k,l,n⟩ := d.distinct
  obtain ⟨i,j,t⟩ := d.rotation
  have left : Wait H p R K u w := ⟨hu,hw,⟨k,n,d.triangle.1⟩,i⟩
  have mid : Wait H p R K w v := ⟨hw,hv,⟨n,l,d.triangle.2.1⟩,j⟩
  have endW : Wait H p R K v u := ⟨hv,hu,⟨l,k,d.triangle.2.2⟩,t⟩
  have bad := π.necessary (fun _ _ h => d.proper h.2.2) left
    ((ReflTransGen.single mid).tail endW)
  exact d.basis.left (d.tip.symm.trans (bad.symm.trans (j.trans d.mate)))

theorem Contact.sharp [Finite W] :
    Proper G (result p m u v a b B C) ∧
    Plan (erase G (· = m)) p (result p m u v a b B C) (· ≠ u) ∧
    ¬Plan (erase G (· = m)) p (result p m u v a b B C) (fun _ => True) :=
  ⟨d.proper,d.one_repeat,d.must_repeat trivial trivial trivial⟩

end Turn

end
end FourColor.Augment.Local.Port.Vertex.Exchange
