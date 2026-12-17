import Mettapedia.Combinatorics.WitnessRigidity.ClashRank

/-!
# Counting intersections with a common shifted output
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Clash

open Lift

open Palette

variable {I Y : Type*} [Fintype I] [DecidableEq I] [AddCommGroup Y] [Module F Y]
  {P : Input I → Y} {d : Vec I}

def full (p : (I → Bool) × Vec I) : Input I := (digits p.1,p.2)

omit [Fintype I] [DecidableEq I] in
theorem full_inj : Function.Injective (full (I := I)) := by
  intro a b e
  have t : digits a.1 = digits b.1 := congrArg Prod.fst e
  refine Prod.ext (funext fun i => ?_) (congrArg (@Prod.snd (Vec I) (Vec I)) e)
  have f := congrFun t i
  exact (by decide : ∀ a b : Bool, (if a then (1:F) else -1) =
    (if b then (1:F) else -1) → a = b) _ _ f

def overlap {A : Type*} [Fintype A] [DecidableEq Y] (P : Input I → Y)
    (t : A → Input I) (d : Vec I) : ℕ :=
  #{a | P (t a) = P (t a + rise d)}

variable [DecidableEq Y]

theorem pair_count (q : Quadratic P) (s : Agrees P) (d : Vec I) :
    2^supportSize d * overlap P full d ≤ 2^Fintype.card I * 3^Fintype.card I := by
  let T : Finset ((I → Bool) × Vec I) := {a | P (full a) = P (full a + rise d)}
  by_cases n : T.Nonempty
  · obtain ⟨a,g⟩ := n
    have r := certificate (p := full a) (d := d) q s (signs_valid (digits_ne a.1) a.2) (mem_filter.mp g).2
    have z (x : T) : P (full x.val) = P (full x.val + rise d) := (mem_filter.mp x.property).2
    unfold overlap
    rw [← Fintype.card_coe]
    exact signs_bound (q.lin (rise d)) (fun x : T => full x.val)
      (full_inj.comp Subtype.val_injective) (fun x => digits_ne _) (fun x y => same q (z x) (z y)) r
  change _ * T.card ≤ _
  rw [not_nonempty_iff_eq_empty.mp n]
  simp

end Clash
end Mettapedia.Combinatorics.WitnessRigidity
