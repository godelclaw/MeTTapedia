import MettapediaFourColor.LocalPortSidePaint

/-!
# Junctions connected by alternating links

Distinguish certain vertices as junctions. Elsewhere two
successive edges have different labels, so the part between
junctions is two-colourable. Read the attachment by its actual
ordered endpoints. Returning to the very same attachment gives
no constraint.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {U : Type} {H : SimpleGraph U} {S : U → Prop} {x y z w : U}
  {a c : U → F2} {t : U → U → F2}

structure Network (H : SimpleGraph U) (S : U → Prop) (t : U → U → F2) : Prop where
  swap : ∀ ⦃x y⦄, H.Adj x y → t x y = t y x
  turn : ∀ ⦃x y z⦄, ¬S y → H.Adj x y → H.Adj y z → t x y = t y z → x = z

def Contact (H : SimpleGraph U) (S : U → Prop) (x y : U) :=
  S x ∧ ¬S y ∧ H.Adj x y

def Different (x y w z : U) := x = w → y ≠ z

def Consistent (H : SimpleGraph U) (S : U → Prop) (t : U → U → F2) (a : U → F2) :=
  OnPart H S a ∧
  ∀ ⦃x y w z⦄, Contact H S x y → Contact H S w z → Different x y w z →
    (rest H S).Reachable y z → a x + t x y ≠ a w + t w z

def Bit (H : SimpleGraph U) (c : U → F2) := ∀ ⦃x y⦄, H.Adj x y → c x ≠ c y

theorem interior (net : Network H S t) : ∃ c, Bit (rest H S) c :=
  two (t := t) ⟨fun _ _ h => net.swap h.1,
    fun _ _ _ e f => net.turn e.2.2 e.1 f.1⟩

theorem step (net : Network H S t) (ok : Bit (rest H S) c)
    (e : H.Adj x y) (d : (rest H S).Adj y z) (ne : x ≠ z) :
    c y + t x y = c z + t y z := by
  have diff : t x y ≠ t y z := fun eq => ne (net.turn d.2.1 e d.1 eq)
  exact (show ∀ a b i j : F2, a ≠ b → i ≠ j → a + i = b + j by decide +kernel)
    _ _ _ _ (ok d) diff

theorem along (net : Network H S t) (ok : Bit (rest H S) c)
    (e : H.Adj x y) (p : (rest H S).Walk y z) (f : Contact H S w z)
    (simple : p.support.Nodup) (off : x ∉ p.support)
    (diff : Different x y w z) :
    c y + t x y ≠ c z + t w z := by
  induction p generalizing x with
  | @nil i =>
    have ne : x ≠ w := fun eq => diff eq rfl
    intro h
    apply ne
    apply net.turn f.2.1 e f.2.2.symm
    exact (add_left_cancel h).trans (net.swap f.2.2)
  | @cons i j k d p ih =>
    rw [Walk.support_cons,List.nodup_cons] at simple
    have ne : x ≠ j := by
      intro h
      exact off (List.mem_cons_of_mem _ (h.symm ▸ p.start_mem_support))
    rw [step net ok e d ne]
    exact ih d.1 f simple.2 simple.1 (fun h => (d.2.1 (h.symm ▸ f.1)).elim)

theorem transmit (net : Network H S t) (ok : Bit (rest H S) c)
    (e : Contact H S x y) (f : Contact H S w z)
    (diff : Different x y w z) (path : (rest H S).Reachable y z) :
    c y + t x y ≠ c z + t w z := by
  classical
  obtain ⟨p⟩ := path
  have clear {i j} (q : (rest H S).Walk i j) (start : ¬S i) : x ∉ q.support := by
    induction q with
    | @nil i => simpa using (show x ≠ i from fun h => start (h ▸ e.1))
    | cons h q ih =>
      rw [Walk.support_cons,List.mem_cons]
      exact fun a => a.elim (fun eq => start (eq ▸ e.1)) (ih h.2.2)
  exact along net ok e.2.2 p.toPath.val f
    ((Walk.isPath_def _).mp p.toPath.property) (clear _ e.2.1) diff

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
