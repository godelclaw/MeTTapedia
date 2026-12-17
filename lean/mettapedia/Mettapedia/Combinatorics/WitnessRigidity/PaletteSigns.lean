import Mettapedia.Combinatorics.WitnessRigidity.PaletteCut

/-!
# Extending observations from signs and from one missing site
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Palette

open Lift

variable {I : Type*} {f : Input I → F}

theorem signs_pair (x : Vec I) : ∃ a b, Signs a ∧ Signs b ∧ x = -(a+b) := by
  have t : ∀ c : F, ∃ d e, d ≠ 0 ∧ e ≠ 0 ∧ c = -(d+e) := by decide
  choose a b u v e using fun i => t (x i)
  exact ⟨a,b,u,v,funext e⟩

theorem affine_extend (g : Input I → F)
    (line : ∀ a b, g (-(a+b)) = -(g a+g b))
    (base : ∀ p : Input I, Signs p.1 → g p = 0) (p : Input I) : g p = 0 := by
  obtain ⟨a,b,u,v,e⟩ := signs_pair p.1
  have form : p = -((a,p.2)+(b,p.2)) := Prod.ext e (by simp [twice])
  rw [form,line,base _ u,base _ v]
  simp

theorem move_value (h : Quadratic f) (p v w : Input I) :
    f (p+v+w) - f (p+v) = f (p+w) - f p + polar f w v := by
  rw [tilt_add (f := f) (p+v) w,tilt_add (f := f) p w,tilt_move h]
  ring

theorem shift_extend (h : Quadratic f) (v : Input I)
    (base : ∀ p : Input I, Signs p.1 → f (p+v) = f p) (p : Input I) :
    f (p+v) = f p := by
  apply sub_eq_zero.mp
  apply affine_extend (fun u => f (u+v) - f u) _ (fun u t => sub_eq_zero.mpr (base u t)) p
  intro a b
  simp only [tilt_add (f := f) (-(a+b)) v,tilt_add (f := f) a v,tilt_add (f := f) b v,
    tilt,h.neg,h v]
  linear_combination triple (f v) - triple (f 0)

def OpenAt (i : I) (x : Vec I) := x i = 0 ∧ ∀ j, j ≠ i → x j ≠ 0

theorem fill [Fintype I] (h : Quadratic f) (c : F)
    (base : ∀ p : Input I, Signs p.1 → f p = c)
    (along : ∀ i, ∃ p : Input I, OpenAt i p.1 ∧ f p = c) (p : Input I) :
    f p = c := by
  classical
  let dir (i : I) : Input I := (Pi.single i 1,0)
  have join (i : I) :
      polar f (dir i) (dir i) = 0 := by
    obtain ⟨b,⟨z,t⟩,e⟩ := along i
    have d := line_sum h b (dir i)
    have plus : Signs (b+dir i).1 := by
      intro j
      by_cases ji : j = i
      · subst j; simp [dir,z]
      simp [dir,ji,t j ji]
    have minus : Signs (b-dir i).1 := by
      intro j
      by_cases ji : j = i
      · subst j; simp [dir,z]
      simp [dir,ji,t j ji]
    rw [e,base _ plus,base _ minus,triple] at d
    exact d.symm
  suffices wide : ∀ S : Finset I, ∀ b : Input I, (∀ j ∉ S, b.1 j ≠ 0) → f b = c from
    wide univ p (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty => exact fun b k => base b fun j => k j (by simp)
  | @insert i T _ ih =>
    intro b k
    by_cases z : b.1 i = 0
    · have l := line_sum h b (dir i)
      have good (j : I) (jT : j ∉ T) (n : j ≠ i) : b.1 j ≠ 0 :=
        k j (by simp [n,jT])
      have a : ∀ j ∉ T, (b+dir i).1 j ≠ 0 := by
        intro j jt
        by_cases ji : j = i
        · subst j; simp [dir,z]
        simp [dir,ji,good j jt ji]
      have d : ∀ j ∉ T, (b-dir i).1 j ≠ 0 := by
        intro j jt
        by_cases ji : j = i
        · subst j; simp [dir,z]
        simp [dir,ji,good j jt ji]
      rw [ih _ a,ih _ d,join i] at l
      linear_combination l - triple c
    apply ih
    intro j jt
    by_cases ji : j = i
    · exact ji.symm ▸ z
    exact k j (by simp [ji,jt])

end Palette
end Mettapedia.Combinatorics.WitnessRigidity
