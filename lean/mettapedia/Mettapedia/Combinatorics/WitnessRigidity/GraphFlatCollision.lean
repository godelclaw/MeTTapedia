import Mettapedia.Combinatorics.WitnessRigidity.GraphFlatSection

/-!
# A bound for each collision class
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.GraphFlat
open scoped Classical
open Finset Module Cross Cross.Ternary
variable {I J Y : Type*} [AddCommGroup Y] [Module F Y]

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {P : Vec I → Y} {M : Family I J Y}
variable {t : Tag I} {x y : Double I J}

theorem difference (h : Midpoint M) (r : x ∈ sectionAt P M t) (u : y ∈ sectionAt P M t)
    (e : horizontal x = horizontal y) :
    vertical M (Pencil.middle (left t) (right t)) (x.1.1.2 - y.1.1.2) = 0 := by
  obtain ⟨l,m⟩ := extract r
  obtain ⟨p,q⟩ := extract u
  obtain ⟨a,b⟩ := Prod.mk.inj e
  have g : signsOf x.1.2 + signsOf x.2.2 = signsOf y.1.2 + signsOf y.2.2 := by rw [a,b]
  have z := repeated h m q (l.trans p.symm) g
  rw [a,sub_self] at z
  exact z

def directions (M : Family I J Y) (t : Tag I) :=
  univ.filter (fun d => vertical M (Pencil.middle (left t) (right t)) d = 0)

theorem section_size (P : Vec I → Y) (h : Midpoint M) (g : Kernel M) (t : Tag I) :
    #(sectionAt P M t) ≤ #(directions M t) * 2 ^ Fintype.card J := by
  apply le_trans _ (Nat.mul_le_mul_left _ (order h g P t))
  apply card_le_mul_card_image
  intro b hb
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  apply card_le_card_of_injOn (fun x => x.1.1.2 - y.1.1.2)
  · intro x hx
    obtain ⟨r,e⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_univ _,difference h r hy e⟩
  intro x hx z hz v
  obtain ⟨r,e⟩ := mem_filter.mp hx
  obtain ⟨u,f⟩ := mem_filter.mp hz
  exact unique r u (e.trans f.symm) (sub_left_inj.mp v)

theorem energy (P : Vec I → Y) (h : Midpoint M) (g : Kernel M) :
    #(collisions P M) ≤ (∑ t, #(directions M t)) * 2 ^ Fintype.card J := by
  rw [card_eq_sum_card_fiberwise (s := collisions P M) (f := tag) (fun _ _ => mem_univ _),
    sum_mul]
  exact sum_le_sum fun t _ => section_size P h g t

end Mettapedia.Combinatorics.WitnessRigidity.GraphFlat
