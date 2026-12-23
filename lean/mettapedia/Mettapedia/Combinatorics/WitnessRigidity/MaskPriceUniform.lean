import Mettapedia.Combinatorics.WitnessRigidity.MaskPriceReward

/-!
# Exact distribution of both colors at the exceptional inputs
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.MaskPrice
open Finset ParityFace LocalCertificate.Cylinder
open scoped Classical
namespace TwoHalves
variable {G : Type*} [Fintype G] [AddCommGroup G]
variable {p : Word G → Bool} {ψ : Equiv.Perm G}
variable {x : Word G} {a b : NZ G}

def cell (g u : G) := univ.filter (fun x : Word G => left x = g ∧ right x = u)

theorem left_count (h : Binary G) (g g' u : G) : (cell g u).card = (cell g' u).card := by
  by_cases he : g = g'
  · rw [he]
  obtain ⟨a,ha⟩ := different he
  refine card_bij' (fun x _ => flip (.inl a) x) (fun x _ => flip (.inl a) x) ?_ ?_
    (fun x _ => twice _ x) (fun x _ => twice _ x)
  · intro x hx
    obtain ⟨_,hg,hu⟩ := mem_filter.mp hx
    simp [cell,(left_flip h x a).1,(left_flip h x a).2,hg,hu,ha]
  intro x hx
  obtain ⟨_,hg,hu⟩ := mem_filter.mp hx
  simp [cell,(left_flip h x a).1,(left_flip h x a).2,hg,hu,← ha,add_assoc,h _]

theorem right_count (h : Binary G) (g u u' : G) : (cell g u).card = (cell g u').card := by
  by_cases he : u = u'
  · rw [he]
  obtain ⟨a,ha⟩ := different he
  refine card_bij' (fun x _ => flip (.inr a) x) (fun x _ => flip (.inr a) x) ?_ ?_
    (fun x _ => twice _ x) (fun x _ => twice _ x)
  · intro x hx
    obtain ⟨_,hg,hu⟩ := mem_filter.mp hx
    simp [cell,(right_flip h x a).1,(right_flip h x a).2,hg,hu,ha]
  intro x hx
  obtain ⟨_,hg,hu⟩ := mem_filter.mp hx
  simp [cell,(right_flip h x a).1,(right_flip h x a).2,hg,hu,← ha,add_assoc,h _]

def volume (G : Type*) [Fintype G] [AddCommGroup G] := (cell (0 : G) 0).card

theorem positive : 0 < volume G := by
  apply card_pos.mpr
  exact ⟨fun _ => false,by simp [cell,left,right,Labels.color]⟩

theorem count (h : Binary G) (p : Word G → Bool) (ψ : Equiv.Perm G) (g : G) :
    ((errors p (test ψ p)).filter (fun x => left x = g)).card = volume G := by
  have he : (errors p (test ψ p)).filter (fun x => left x = g) = cell g (ψ g) := by
    ext x
    by_cases hx : left x = g
    · simp [errors,error,hx,cell,eq_comm]
    simp [hx,cell]
  rw [he,left_count h g 0,right_count h _ (ψ g) 0]
  rfl

theorem uniform (h : Binary G) (p : Word G → Bool) (ψ : Equiv.Perm G) (w : G → ℕ) :
    ∑ x ∈ errors p (test ψ p), w (left x) = volume G * ∑ g, w g := by
  rw [← sum_fiberwise_of_maps_to (s := errors p (test ψ p)) (t := univ) (g := left)
    (fun _ _ => mem_univ _),mul_sum]
  refine sum_congr rfl fun g _ => ?_
  rw [sum_congr rfl (fun x hx => congrArg w (mem_filter.mp hx).2),sum_const,
    smul_eq_mul,count h]

theorem exception_count (h : Binary G) (p : Word G → Bool) (ψ : Equiv.Perm G) :
    (errors p (test ψ p)).card = volume G * Fintype.card G := by
  simpa using uniform h p ψ (fun _ => 1)

end TwoHalves

end Mettapedia.Combinatorics.WitnessRigidity.MaskPrice
