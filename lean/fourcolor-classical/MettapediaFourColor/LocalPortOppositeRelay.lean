import MettapediaFourColor.LocalPortOppositeRoute

/-!
# Two geometric reasons an opening must escape

One path back from either specified exit suffices, however long that
path is. A second possibility uses a neighbouring six. It suffices that
the chosen exit and the seam on the near side of the six are fives.
There is no degree restriction at the unused exit.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Opposite
open SimpleGraph Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Fin.NatCast
open Triple (Rows Atlas Lead dart Thin Passage same)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
variable {W : Type} {G : SimpleGraph W} {R : Data G} {h : W} {J Y : Fin 7 → W}
  {p : W → Ink} {S : W → Prop} [G.LocallyFinite]

theorem path_back (tri : Triangular R) (f : Triple.Turn R S h J Y)
    (mid : Thin G S (J 1)) (i : Fin 7) (exit : i = 4 ∨ i = 5)
    (back : Relation.ReflTransGen (Passage R S) (J i) (J 1)) :
    let e := dart (f.row.wheel.spoke 1)
    Step R S e e :=
  .direct (.via f i exit (.refl _)
    (Triple.route tri back mid (f.row.wheel.spoke i) (f.row.wheel.spoke 1)))

private theorem at_exit {v x y : W} (l : Thin G S v) (a : G.Adj x v) (b : G.Adj y v) :
    Lead R S (dart a) (dart b) :=
  .trans (.flip _) ((Lead.five l.free l.degree a.symm b.symm).trans (.flip _))

theorem relay (tri : Triangular R) (f : Triple.Turn R S h J Y)
    (first : ∀ i : Fin 7, i.val < 3 → G.degree (J i) = 5)
    (side : (S (J 3) ∧ G.degree (J 3) = 6 ∧ Thin G S (J 4) ∧ Thin G S (Y 3)) ∨
            (S (J 6) ∧ G.degree (J 6) = 6 ∧ Thin G S (J 5) ∧ Thin G S (Y 0))) :
    let e := dart (f.row.wheel.spoke 1)
    Step R S e e := by
  let w := f.row.wheel
  have t (k : Fin 7) (s : k.val < 3) : Thin G S (J k) := ⟨f.run k s,first k s⟩
  rcases side with ⟨u,n,x,y⟩ | ⟨u,n,x,y⟩
  · have seam : G.Adj (J 3) (Y 3) := (w.link 3 3).mpr (.inr rfl)
    have l : G.Adj (Y 3) (J 2) := ((w.link 2 3).mpr (.inl rfl)).symm
    exact .bend (w.next 3) (w.next 2).symm seam u n (.inl (f.before tri))
      (.via f 4 (.inl rfl) (.refl _) (at_exit x _ _))
      (same (t 2 (by decide)) (t 1 (by decide)) (w.next 1).symm _ _)
      ((same y (t 2 (by decide)) l seam l).trans
        (same (t 2 (by decide)) (t 1 (by decide)) (w.next 1).symm l (w.spoke 1)))
  have seam : G.Adj (J 6) (Y 0) := (w.link 6 0).mpr (.inl rfl)
  have l : G.Adj (Y 0) (J 0) := ((w.link 0 0).mpr (.inr rfl)).symm
  exact .bend (w.next 5).symm (w.next 6) seam u n (.inr (f.after tri))
    (.via f 5 (.inr rfl) (.refl _) (at_exit x _ _))
    (same (t 0 (by decide)) (t 1 (by decide)) (w.next 0) _ _)
    ((same y (t 0 (by decide)) l seam l).trans
      (same (t 0 (by decide)) (t 1 (by decide)) (w.next 0) l (w.spoke 1)))

/-- The isolated centres are determined by the local degrees and the
side chosen. Only seven centres need be made available. -/
def patch (h : W) (J Y : Fin 7 → W) (left : Bool) (x : W) : Prop :=
  core h J x ∨ if left then x = J 3 ∨ x = J 4 ∨ x = Y 3
                        else x = J 6 ∨ x = J 5 ∨ x = Y 0

def near (G : SimpleGraph W) [G.LocallyFinite] (J Y : Fin 7 → W) (left : Bool) : Prop :=
  if left then G.degree (J 3) = 6 ∧ G.degree (J 4) = 5 ∧ G.degree (Y 3) = 5
          else G.degree (J 6) = 6 ∧ G.degree (J 5) = 5 ∧ G.degree (Y 0) = 5

theorem repair [Finite W] (atlas : Atlas R) (cuts : Cuts R) (b : Rows R h J Y)
    (r : RimAt R h (spokes J)) (d : Divides (erase G (· = h)) (spokes J))
    (first : ∀ i : Fin 7, i.val < 3 → G.degree (J i) = 5)
    (left : Bool) (side : near G J Y left) (start : Defect G h (J 1) p) :
    ∃ q, Vertex.Route (erase G (patch h J Y left)) p q ∧ Vertex.Proper G q := by
  have sites (i : Fin 7) (k : i.val < 3) : patch h J Y left (J i) := by
    left; left
    fin_cases i
    · exact .inr (.inr rfl)
    · exact .inr (.inl rfl)
    · exact .inl rfl
    all_goals contradiction
  let f : Triple.Turn R (patch h J Y left) h J Y := ⟨b,r,d,.inl (.inr rfl),sites⟩
  apply closes (e := dart (b.wheel.spoke 1)) atlas cuts _ start
  apply Relation.TransGen.single
  apply relay atlas.geo.triangular f first
  cases left <;> simp only [near,Bool.false_eq_true,ite_true,ite_false] at side
  · exact .inr ⟨.inr (.inl rfl),side.1,⟨.inr (.inr (.inl rfl)),side.2.1⟩,
      ⟨.inr (.inr (.inr rfl)),side.2.2⟩⟩
  exact .inl ⟨.inr (.inl rfl),side.1,⟨.inr (.inr (.inl rfl)),side.2.1⟩,
    ⟨.inr (.inr (.inr rfl)),side.2.2⟩⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Opposite
