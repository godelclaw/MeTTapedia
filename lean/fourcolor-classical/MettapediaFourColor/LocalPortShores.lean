import MettapediaFourColor.LocalPortTag

/-!
# A separator returns to the same two labels

First read an arbitrary bit that is constant on every component
of each layer. Applying conservation to its two tagged copies
forces the same bit on each side at both crossings.
-/
namespace FourColor.Augment.Local.Port.Dual
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24OrbitFaceCyclicOrder GoertzelV24BridgelessFaceTwoSided
open GoertzelV24TwoDefectParity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
  {u : Face D} {m n : G.Dart} {p q : Face D → Ink} {f h : Sym2 V → Ink}

variable {k : ℕ} [NeZero k] {S : V → Prop} {d : Fin k → G.Dart} {i j : Fin k}

namespace PortRing

variable (b : PortRing D S d)

include sphere b in
theorem field_zero (g : Geometry G)
    (label : Face D → F2)
    (agree : ∀ ⦃u v⦄, (Outside D S).Adj u v → label u = label v → p u = p v)
    {x : V} (away : ∀ l, (d l).fst ≠ x) : amount G (field D S p) x = 0 := by
  obtain ⟨y,z,w,yz,yw,zw,t⟩ := Finset.card_eq_three.mp
    ((G.card_neighborFinset_eq_degree x).trans
      ((degree_instance_independent x _ _).trans (g.cubic x)))
  have mem (r) : G.Adj x r ↔ r ∈ ({y,z,w} : Finset V) := by rw [← mem_neighborFinset,t]
  have a := (mem y).mpr (by simp)
  have f := (mem z).mpr (by simp)
  have h := (mem w).mpr (by simp)
  rw [amount_at g a f h yz yw zw]
  by_cases sx : S x
  · have same {j} (r : G.Adj x j) : S j := by
      by_contra m
      obtain ⟨l,e⟩ := b.onto ⟨(x,j),r⟩ sx m
      exact away l (congrArg (fun e : G.Dart => e.fst) e)
    simp [read_field,sx,same a,same f,same h]
  exact field_off sphere g sx label agree a f h yz yw zw

include sphere b in
theorem field_pair (g : Geometry G) (ne : i ≠ j)
    (label : Face D → F2)
    (agree : ∀ ⦃u v⦄, (Outside D S).Adj u v → label u = label v → p u = p v)
    (jumps : ∀ l, (p (left D (d l))).2 ≠ (p (left D (d (l + 1)))).2 ↔ l = i ∨ l = j) :
    tag (p (left D (d i))) (p (left D (d (i+1)))) =
    tag (p (left D (d j))) (p (left D (d (j+1)))) := by
  have join : ∑ l ∈ ({(d i).fst, (d j).fst} : Finset V), amount G (field D S p) l = 0 := by
    apply sum_vertexKirchhoffSum_on_boundary_eq_zero (G := G) (fun e => field D S p e.val)
    intro x n
    change amount G (field D S p) x = 0
    by_cases side : ∃ l, (d l).fst = x
    · obtain ⟨l,rfl⟩ := side
      have off : ¬(l = i ∨ l = j) := by
        rintro (rfl|rfl) <;> exact n (by simp)
      rw [field_port b g,tag,ite_eq_left (not_not.mp (mt (jumps l).mp off))]
    exact field_zero sphere b g label agree (not_exists.mp side)
  have diff : (d i).fst ≠ (d j).fst := fun e => ne (b.one e)
  rw [Finset.sum_pair diff,field_port b g,field_port b g,ink_zero] at join
  exact join

end PortRing

theorem between_step (ne : i ≠ j) (l : Fin k) :
    ¬(between i j l ↔ between i j (l+1)) ↔ l = i ∨ l = j := by
  have split : (l+1).val = l.val+1 ∨ (l+1).val = 0 ∧ l.val+1 = k := by
    rw [Fin.val_add,Fin.val_one',Nat.add_mod_mod]
    rcases lt_or_ge (l.val+1) k with h|h
    · exact .inl (Nat.mod_eq_of_lt h)
    have e : l.val + 1 = k := by omega
    exact .inr ⟨by rw [e,Nat.mod_self],e⟩
  unfold between
  omega

theorem shore_jumps {t : Fin k → F2} (ne : i ≠ j)
    (b : ∀ l, t l ≠ 0 ↔ between i j l) (l : Fin k) :
    t l ≠ t (l+1) ↔ l = i ∨ l = j := by
  rw [← between_step ne,← b,← b]
  exact (show ∀ x y : F2, x ≠ y ↔ ¬ (x ≠ 0 ↔ y ≠ 0) by decide +kernel) _ _

theorem shore_sides {t : Fin k → F2} (ne : i ≠ j)
    (b : ∀ l, t l ≠ 0 ↔ between i j l) :
    t i = t (j+1) ∧ t (i+1) = t j := by
  have change := shore_jumps ne b
  have p := (change i).mpr (.inl rfl)
  have q := (change j).mpr (.inr rfl)
  have u : t i ≠ t j := by
    rw [(show ∀ x y : F2, x ≠ y ↔ ¬ (x ≠ 0 ↔ y ≠ 0) by decide +kernel),b,b]
    unfold between
    omega
  exact (show ∀ x y z w : F2, x ≠ y → z ≠ w → x ≠ z → x = w ∧ y = z by
    decide +kernel) _ _ _ _ p q u

end
end FourColor.Augment.Local.Port.Dual
