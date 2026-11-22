import MettapediaFourColor.TwoTipFourRecognition

/-! Literal induced four- and five-cycle embeddings from actual edge data. -/
namespace FourColor.SmallCycleEmbeddings
open SimpleGraph

noncomputable section

variable {V : Type} {G : SimpleGraph V}

def four (h a x b : V)
    (ha : G.Adj h a) (ax : G.Adj a x) (xb : G.Adj x b) (bh : G.Adj b h)
    (hx : h ≠ x) (ab : a ≠ b) (nohx : ¬ G.Adj h x) (noab : ¬ G.Adj a b) :
    cycleGraph 4 ↪g G where
  toFun := ![h,a,x,b]
  inj' := by
    have hab := ha.ne
    have hax := ax.ne
    have hxb := xb.ne
    have hbh := bh.ne
    intro i j same
    fin_cases i <;> fin_cases j <;> simp_all
  map_rel_iff' := by
    intro i j
    fin_cases i <;> fin_cases j
    all_goals first
      | exact ⟨fun _ => by decide,fun _ => ha⟩
      | exact ⟨fun _ => by decide,fun _ => ha.symm⟩
      | exact ⟨fun _ => by decide,fun _ => ax⟩
      | exact ⟨fun _ => by decide,fun _ => ax.symm⟩
      | exact ⟨fun _ => by decide,fun _ => xb⟩
      | exact ⟨fun _ => by decide,fun _ => xb.symm⟩
      | exact ⟨fun _ => by decide,fun _ => bh⟩
      | exact ⟨fun _ => by decide,fun _ => bh.symm⟩
      | exact ⟨fun edge => False.elim (nohx edge),
          fun edge => False.elim (by revert edge; decide)⟩
      | exact ⟨fun edge => False.elim (nohx edge.symm),
          fun edge => False.elim (by revert edge; decide)⟩
      | exact ⟨fun edge => False.elim (noab edge),
          fun edge => False.elim (by revert edge; decide)⟩
      | exact ⟨fun edge => False.elim (noab edge.symm),
          fun edge => False.elim (by revert edge; decide)⟩
      | exact ⟨fun edge => False.elim (edge.ne rfl),
          fun edge => False.elim (by revert edge; decide)⟩

def five (h a x y b : V) (injective : Function.Injective ![h, a, x, y, b])
    (ha : G.Adj h a) (ax : G.Adj a x) (xy : G.Adj x y)
    (yb : G.Adj y b) (bh : G.Adj b h)
    (nohx : ¬ G.Adj h x) (nohy : ¬ G.Adj h y) (noay : ¬ G.Adj a y)
    (noab : ¬ G.Adj a b) (noxb : ¬ G.Adj x b) : cycleGraph 5 ↪g G where
  toFun := ![h, a, x, y, b]
  inj' := injective
  map_rel_iff' := by
    intro i j
    fin_cases i <;> fin_cases j
    all_goals first
      | exact ⟨fun _ => by decide,fun _ => ha⟩
      | exact ⟨fun _ => by decide,fun _ => ha.symm⟩
      | exact ⟨fun _ => by decide,fun _ => ax⟩
      | exact ⟨fun _ => by decide,fun _ => ax.symm⟩
      | exact ⟨fun _ => by decide,fun _ => xy⟩
      | exact ⟨fun _ => by decide,fun _ => xy.symm⟩
      | exact ⟨fun _ => by decide,fun _ => yb⟩
      | exact ⟨fun _ => by decide,fun _ => yb.symm⟩
      | exact ⟨fun _ => by decide,fun _ => bh⟩
      | exact ⟨fun _ => by decide,fun _ => bh.symm⟩
      | exact ⟨fun edge => False.elim (nohx edge),
          fun edge => False.elim (by revert edge; decide)⟩
      | exact ⟨fun edge => False.elim (nohx edge.symm),
          fun edge => False.elim (by revert edge; decide)⟩
      | exact ⟨fun edge => False.elim (nohy edge),
          fun edge => False.elim (by revert edge; decide)⟩
      | exact ⟨fun edge => False.elim (nohy edge.symm),
          fun edge => False.elim (by revert edge; decide)⟩
      | exact ⟨fun edge => False.elim (noay edge),
          fun edge => False.elim (by revert edge; decide)⟩
      | exact ⟨fun edge => False.elim (noay edge.symm),
          fun edge => False.elim (by revert edge; decide)⟩
      | exact ⟨fun edge => False.elim (noab edge),
          fun edge => False.elim (by revert edge; decide)⟩
      | exact ⟨fun edge => False.elim (noab edge.symm),
          fun edge => False.elim (by revert edge; decide)⟩
      | exact ⟨fun edge => False.elim (noxb edge),
          fun edge => False.elim (by revert edge; decide)⟩
      | exact ⟨fun edge => False.elim (noxb edge.symm),
          fun edge => False.elim (by revert edge; decide)⟩
      | exact ⟨fun edge => False.elim (edge.ne rfl),
          fun edge => False.elim (by revert edge; decide)⟩

end
end FourColor.SmallCycleEmbeddings
