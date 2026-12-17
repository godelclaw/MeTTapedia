import Mettapedia.GraphTheory.FourColor.GoertzelV24CubicSmallBoundaryCycle
import MettapediaFourColor.LocalNeighbours
import MettapediaFourColor.FiniteCylinder

/-!
# Identifying triangle centres with the cubic cylinder

The face type and column give the centre. Reversing each dart of
the existing triangulation gives one directed edge of the cylinder.
The correspondence is bijective, including at the two caps.
-/
namespace FourColor.Augment.Local.Barrel
open SimpleGraph Mettapedia.GraphTheory.FourColor
open CylinderDarts
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
attribute [local instance] Classical.propDecidable
variable {k : ℕ}

abbrev D (k : ℕ) := CylinderDarts.Dart k (Fin 6)
abbrev turn := FiniteCylinder.cycle

def height : Kind k → Fin (2*k+4)
  | .inl false => 0
  | .inl true => Fin.last (2*k+3)
  | .inr (false,r) => ⟨2*r.val+1,by omega⟩
  | .inr (true,r) => ⟨2*r.val+2,by omega⟩

def center (d : D k) : V k := (height d.1.1,d.2)

theorem height_inj : Function.Injective (height (k := k)) := by
  rintro (a|⟨a,r⟩) (b|⟨b,t⟩)
  all_goals cases a <;> cases b <;> simp [-Fin.val_eq_zero_iff,height,Fin.ext_iff] <;> omega

theorem turn_next : ∀ i : Fin 6, follows 6 i.val (turn i).val := by
  unfold follows
  decide +kernel

theorem turn_prev (i : Fin 6) : follows 6 (turn.symm i).val i.val := by
  simpa using turn_next (turn.symm i)

set_option maxHeartbeats 1200000 in
-- There are twelve dart positions and two exceptional interfaces.
theorem flipped (d : D k) : (graph k).Adj (center d) (center (CylinderDarts.flip k turn d)) := by
  rcases d with ⟨⟨kind,p⟩,j⟩
  have a := turn_next j
  have b := turn_prev j
  unfold follows at a b
  rcases kind with s|⟨s,r⟩
  all_goals cases s <;> fin_cases p <;> simp only [CylinderDarts.flip] <;> try split
  all_goals
    change wire _ _ ∨ strip _ _
    simp only [wire,strip,ht,dep,col,pos,len,cap,center,height,Fin.val_zero,Fin.val_last,
      follows,previous,CylinderDarts.next,true_or,ite_true]
    first
    | left; (try simp only [true_and]); omega
    | right; (try split_ifs) <;> (try simp only [true_and]) <;> omega

def directed (d : D k) : (graph k).Dart :=
  ⟨(center d,center (CylinderDarts.flip k turn d)),flipped d⟩

set_option maxHeartbeats 1200000 in
-- Compare all pairs of positions at each type of face.
theorem directed_inj : Function.Injective (directed (k := k)) := by
  rintro ⟨⟨v,p⟩,j⟩ ⟨⟨w,q⟩,i⟩ e
  have a := congrArg (fun t : (graph k).Dart => t.fst) e
  change (height v,j) = (height w,i) at a
  obtain ⟨u,rfl⟩ := Prod.mk.inj a
  obtain rfl := height_inj u
  have b := congrArg (fun t : (graph k).Dart => t.snd) e
  change center (CylinderDarts.flip k turn ((v,p),j)) =
    center (CylinderDarts.flip k turn ((v,q),j)) at b
  have t := turn_next j
  have t' := turn_prev j
  unfold follows at t t'
  rcases v with s | ⟨s,r⟩
  all_goals cases s <;> fin_cases p <;> fin_cases q <;> first | rfl | skip
  all_goals
    simp only [CylinderDarts.flip] at b
    (try split_ifs at b) <;> simp only [center,height,Prod.mk.injEq,Fin.ext_iff,
      Fin.val_zero,Fin.val_last,previous,CylinderDarts.next] at b <;> omega

theorem darts_card (k : ℕ) : Fintype.card (graph k).Dart = 3 * Fintype.card (V k) := by
  rw [dart_card_eq_sum_degrees]
  refine Eq.trans (Finset.sum_congr (g := fun _ => 3) rfl (fun x _ => ?_)) ?_
  · exact (GoertzelV24CubicSmallBoundaryCycle.degree_instance_independent x _ _).trans (cubic x)
  simp [mul_comm]

def directedEquiv (k : ℕ) : D k ≃ (graph k).Dart :=
  Equiv.ofBijective directed ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨directed_inj,by rw [darts_card]; simp [D,CylinderDarts.Dart,Kind,Band,V]; omega⟩)

end
end FourColor.Augment.Local.Barrel
