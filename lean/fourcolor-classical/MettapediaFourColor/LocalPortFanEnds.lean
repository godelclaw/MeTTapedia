import MettapediaFourColor.LocalPortFanPatch

/-!
# Keeping the two ends of the fan compatible

The root always retains its colour. On an odd path the tip must
be thin. It meets only the last seam of the path, now the colour
of the root, and one further seam. A fourth colour is available
for the tip after forbidding those two colours and the hub colour.
-/
namespace FourColor.Augment.Local.Port.Wheel
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Dual RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {n : ℕ}
namespace Fan
variable {V : Type} {G : SimpleGraph V} {x : V} {P Y : Index n → V}

def Clear (G : SimpleGraph V) (x v : V) (p : V → Ink) (a : Ink) :=
  ∀ z, z ∉ core G x → G.Adj v z → a ≠ p z

theorem fresh (a b c : Ink) : ∃ t : Ink, t ≠ a ∧ t ≠ b ∧ t ≠ c := by
  revert a b c
  decide +kernel

variable (F : Frame G x P Y) {p : V → Ink}
  (J : Region.Joint G (body x P Y) (endpiece P Y) p)

include F J in
theorem exterior : Vertex.Proper (puncture G x) p := by
  rintro v w ⟨ov,ow,e⟩
  apply J.edge e
  · exact fun a b => (body_patch F).spaced v a ov w b ow e
  exact fun a b => e.ne ((outside_end F a ov).2.trans (outside_end F b ow).2.symm)

include F J in
theorem spoke_clear {i : Index n} (h : n + 3 ≤ i.val) : p (P i) ≠ p x :=
  J.edge (F.spoke i).symm (fun m => False.elim (late F h m))
    (fun _ m => Set.disjoint_left.mp (separate F) (.inl rfl) m)

include F J in
theorem keep_root : Clear G x (P (root n)) p (p (P (root n))) := by
  intro z off edge
  apply J.edge edge
  · exact fun m => False.elim (late F (by simp [root]) m)
  intro _ hz
  rw [(outside_end F hz off).2] at edge
  rcases (F.link _ _).mp edge with e|e
  · rw [wrap] at e
    have := congrArg Fin.val e
    simp [tip] at this
  have := congrArg Fin.val e
  simp [tip,root] at this

include J in
theorem odd_colour (h : (n + 3) % 2 = 1) : p (Y (tip n)) = p (P (root n)) :=
  J.right _ (.inr ⟨h,.inr rfl⟩) _ (.inr ⟨h,.inl rfl⟩)

include F J in
theorem ends (thin_tip : (n + 3) % 2 = 1 → Thin G x P Y (tip n)) :
    ∃ v, v ≠ p x ∧ v ≠ p (P (root n)) ∧ Clear G x (P (tip n)) p v := by
  by_cases odd : (n + 3) % 2 = 1
  · obtain ⟨v,h,k,l⟩ := fresh (p x) (p (P (root n))) (p (Y (root n)))
    refine ⟨v,h,k,fun z off e => ?_⟩
    rcases thin_tip odd z off e with rfl|rfl
    · rwa [odd_colour J odd]
    rwa [tips]
  have outside : P (root n) ∉ endpiece P Y := by
    rintro (eq|⟨o,_⟩)
    · have := congrArg Fin.val (F.petals eq)
      simp [root,tip] at this
    exact odd o
  have link := F.next (tip n)
  rw [tips] at link
  refine ⟨p (P (tip n)),spoke_clear F J (le_refl _),?_,?_⟩
  · exact J.edge link (fun m => False.elim (late F (le_refl _) m)) (fun _ => outside)
  intro z off e
  exact J.edge e (fun m => False.elim (late F (le_refl _) m))
    (fun _ m => odd (outside_end F m off).1)

include J in
theorem thread {v} (k : v ≠ p (P (root n))) :
    ∃ f : ℕ → Ink, f 0 = p (P (root n)) ∧ f (n+3) ≠ v ∧
      ∀ i : Index n, i.val < n+3 → f i.val ≠ f (i.val+1) ∧ f (i.val+1) ≠ p x ∧
        f (i.val+1) ≠ p (Y i) ∧ f (i.val+1) ≠ p (Y (i+1)) := by
  let w := fun j : ℕ => p (Y (j : Index n))
  have striped (j : ℕ) (l : j ≤ n+3) (even : j % 2 = 0) : w j = p x := by
    have val : (j : Index n).val = j := Nat.mod_eq_of_lt (by omega)
    exact J.left _ (.inr (.inr ⟨(j : Index n),by rwa [Marked,val, and_iff_right l],rfl⟩))
      _ (.inl rfl)
  let u := p (P (root n))
  obtain ⟨t,ta,tu,tv⟩ := fresh (p x) u v
  let reserve := if (n + 3) % 2 = 1 then t else v
  have start : u ≠ reserve := by
    unfold reserve
    split
    · exact tu.symm
    exact k.symm
  have even (e : (n + 3) % 2 = 0) : reserve = v := by simp [reserve,e]
  have odd (o : (n + 3) % 2 = 1) : reserve ≠ p x ∧ reserve ≠ w (n+3) ∧ reserve ≠ v := by
    have tip_eq : ((n+3 : ℕ) : Index n) = tip n := Fin.ext (Nat.mod_eq_of_lt (by omega))
    rw [show reserve = t from ite_eq_left o,show w (n+3) = u by
      unfold w
      rw [tip_eq,odd_colour J o]]
    exact ⟨ta,tu,tv⟩
  obtain ⟨f,first,last,step⟩ := Thread.path (n+3) w (p x) reserve u v striped start even odd
  refine ⟨f,first,last,fun i hi => ?_⟩
  simpa only [w,Nat.cast_add,Nat.cast_one,Fin.cast_val_eq_self] using step i.val hi

end Fan
end
end FourColor.Augment.Local.Port.Wheel
