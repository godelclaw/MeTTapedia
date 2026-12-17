import MettapediaFourColor.LocalPolarMarch
import MettapediaFourColor.LocalBarrier

/-! The two vacancies meet -/
namespace FourColor.Augment.Local.Polar
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
variable {n : ℕ}

attribute [local instance] Classical.propDecidable
def Ready (n d : ℕ) := d ≤ n ∧ d % 12 = 0 ∨ d = n + 1

variable {d e : ℕ} (a : n % 12 = 1) (p : Ready n d)

theorem Ready.zero (n : ℕ) : Ready n 0 := .inl ⟨Nat.zero_le _,rfl⟩

theorem Ready.finish (n : ℕ) : Ready n (n + 1) := .inr rfl

theorem Ready.jump (a : n % 12 = 1) (p : Ready n d) (h : d ≤ n) :
    ∃ e, Ready n e ∧ d < e ∧ e ≤ d + 12 := by
  by_cases q : d + 12 ≤ n
  · exact ⟨d + 12,.inl ⟨q,by unfold Ready at p; omega⟩,by omega,le_rfl⟩
  exact ⟨n + 1,.inr rfl,by omega,by omega⟩

theorem read_march (i : Fin (n + 1)) (b : Bool) (t : T) :
    (march n d a p).tag (.inr (i,b,t)) =
    if t = 0 then
      if i.val < d then some 1
      else if (if b then i.val = n else i.val = d) then none else some 0
    else some 0 := by
  cases b <;> by_cases y : t = 0 <;> by_cases h : i.val < d <;>
    simp [Layout.tag,Layout.atSite,march,wave,y,h,fixedTile,looseTile]

theorem cap_march (b : Bool) (t : Option T) :
    (march n d a p).tag (.inl (b,t)) = (cap b t).1 := by cases b <;> rfl

theorem vacancies (h : d ≤ n) :
    Gap (march n d a p).play.val.1 (pin n d false 0) (pin n n true 0) := by
  refine ⟨by simp [pin],?_⟩
  intro x
  change Free (march n d a p).accepts.net x ↔ _
  rw [(march n d a p).accepts.free]
  rcases x with ⟨b,_|t⟩|⟨i,b,t⟩
  · simp [cap_march,cap,pin]
  · simp [cap_march,cap,pin]; split <;> simp
  rw [read_march]
  by_cases z : t = 0
  · subst t
    cases b <;> simp [pin,Fin.ext_iff,min_eq_left h] <;> split_ifs <;> simp <;> omega
  cases b <;> simp [pin,z]

theorem active (h : d ≤ n) : value (march n d a p).play = 2 :=
  (vacancies a p h).count_free

theorem finished : value (march n (n + 1) a (Ready.finish n)).play = 0 := by
  let v := march n (n + 1) a (Ready.finish n)
  change rank v.accepts.net = 0
  rw [rank,Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem]
  intro x
  rw [Finset.mem_filter,v.accepts.free]
  rcases x with ⟨b,_|t⟩|⟨i,b,t⟩
  · simp [v,cap_march,cap]
  · simp [v,cap_march,cap]; split <;> simp
  simp [v,read_march,i.isLt]
  split <;> simp

end
end FourColor.Augment.Local.Polar
