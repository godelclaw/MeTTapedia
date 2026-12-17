import Mettapedia.Combinatorics.WitnessRigidity.EnergyMassBound

/-!
# Flat directions in the equality case
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Energy

open Lift

variable {I Y : Type*} [Fintype I] [DecidableEq I] [AddCommGroup Y] [Module F Y]
  [Fintype Y] [DecidableEq Y] {P : (I → Site) → Y}

def Maximal (P : (I → Site) → Y) : Prop := energy P (weight score) = 144^Fintype.card I

theorem Maximal.even (g : Maximal P) (h : Quadratic P) (d : I → Site) : P d = P (-d) := by
  apply sub_eq_zero.mp
  apply zero_dual
  intro f
  exact (saturate h envelope nonzero (by rw [total]; exact g) d f).1

theorem Maximal.sparse (g : Maximal P) (h : Quadratic P) (d : I → Site)
    (i : I) (z : (d i).1 = 0) (v : Site) : polar P d (Pi.single i v) = 0 := by
  apply zero_dual
  intro f
  have a := (saturate h envelope nonzero (by rw [total]; exact g) d f).2 i
  have b : component (slope h f d) i v = 0 := by rw [flat z a]; rfl
  change f (-polar P d (Pi.single i v)) = 0 at b
  simpa only [map_neg,neg_eq_zero] using b

theorem Maximal.vertical (g : Maximal P) (h : Quadratic P) (d : I → Site)
    (z : ∀ i, (d i).1 = 0) (a : I → Site) : polar P d a = 0 := by
  change h.lin d a = 0
  have e : (∑ i, Pi.single i (a i)) = a := by
    ext i <;> rw [Finset.sum_apply,Fintype.sum_pi_single]
  rw [← e,map_sum]
  exact sum_eq_zero fun i _ => g.sparse h d i (z i) _

theorem Maximal.horizontal (g : Maximal P) (h : Quadratic P)
    (a b : I → Site) (x : ∀ i, (a i).1 = (b i).1) : P a = P b := by
  let d := b-a
  have z : ∀ i, (d i).1 = 0 := fun i => sub_eq_zero.mpr (x i).symm
  have t := difference h d (-(a+b))
  have p : -(a+b)+d = a := by
    refine Eq.trans ?_ (show -(a+a) = a by rw [twice,neg_neg])
    unfold d
    abel
  have q : -(a+b)-d = b := by
    refine Eq.trans ?_ (show -(b+b) = b by rw [twice,neg_neg])
    unfold d
    abel
  rw [p,q,g.even h d,sub_self,LinearMap.neg_apply,Quadratic.lin_apply,
    g.vertical h d z,neg_zero,add_zero] at t
  exact sub_eq_zero.mp t

end Energy
end Mettapedia.Combinatorics.WitnessRigidity
