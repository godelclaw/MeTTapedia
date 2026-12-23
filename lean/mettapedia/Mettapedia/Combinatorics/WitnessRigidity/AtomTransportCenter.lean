import Mettapedia.Combinatorics.WitnessRigidity.AtomTransportSum

/-!
# Pinning the last slot controls the signed distance by observation errors alone
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.AtomTransport
open Finset JointTest TreeTransport UniformTransport ForestTransport ObservationLaw LayerTransport
open scoped Classical


variable {n : ℕ}

theorem three_terms (a b c d : ℝ) :
    |a+d| ≤ |a+b| + |c+b| + |c+d| := by
  calc
    _ = |(a+b-(c+b))+(c+d)| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add_left (abs_sub _ _) _)

theorem opposite (p q : World n → ℝ) (l : Level n) :
    2 * |change p q l false 2 + change p q l true 2| ≤ noise p q l := by
  rw [noise,Fin.sum_univ_three,Fin.sum_univ_three]
  unfold shiftErr
  rw [show (0:Fin 3)-1=2 by decide,show (1:Fin 3)-1=0 by decide,
    show (2:Fin 3)-1=1 by decide,show (0:Fin 3)-2=1 by decide,
    show (1:Fin 3)-2=2 by decide,show (2:Fin 3)-2=0 by decide]
  let d := change p q l
  linarith [three_terms (d false 2) (d true 0) (d false 1) (d true 2),
    three_terms (d false 2) (d true 1) (d false 0) (d true 2)]

theorem pinned {p q : World n → ℝ} (h : p ((Fin.last n,false,2)) = q ((Fin.last n,false,2))) :
    ∑ z, |p z - q z| ≤ 4 * (∑ l, noise p q l) + 3 * ∑ i, ∑ b, linkErr p q i b := by
  have he : change p q (Fin.last n) false 2 = 0 := sub_eq_zero.mpr h
  have hu := opposite p q (Fin.last n)
  have hh := budget_change p q
  simp only [tip,he,abs_zero,add_zero,zero_add] at hh hu
  linarith

end Mettapedia.Combinatorics.WitnessRigidity.AtomTransport
