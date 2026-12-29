import MettapediaFourColor.LocalPortMomentSum

/-!
# Indexing the signed component tests by colour partition

A test contributes only when its entire binary mask agrees with the
partition on the given word. A single disagreement at any pair of
positions rules it out. Branching on these comparisons skips whole
groups at once. The result is the original sum, including multiplicity.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false

inductive Index (k : ℕ) where
  | leaf (l : Law k)
  | fork (i j : Fin k) (same diff : Index k)

namespace Index
variable {k : ℕ} [NeZero k]

def terms : Index k → Law k
  | .leaf l => l
  | .fork _ _ l r => terms l ++ terms r

def checked : Index k → Bool
  | .leaf _ => true
  | .fork i j l r => checked l && checked r &&
    (terms l).all (fun t => t.2.mask i == t.2.mask j) &&
    (terms r).all (fun t => t.2.mask i != t.2.mask j)

def scan (w : Word k) (a : Ink) : Law k → ℤ
  | [] => 0
  | (n,d) :: l => n * value d a w + scan w a l

def pick (w : Word k) (a : Ink) : Index k → ℤ
  | .leaf l => scan w a l
  | .fork i j l r => if layer a w i = layer a w j then pick w a l else pick w a r

def total (w : Word k) (t : Index k) : ℤ :=
  pick w (0,1) t + pick w (1,0) t + pick w (1,1) t

variable (w : Word k) (a : Ink)

theorem append (l r : Law k) : scan w a (l ++ r) = scan w a l + scan w a r := by
  induction l with
  | nil => simp [scan]
  | cons h l ih => simp [scan,ih,add_assoc]

theorem miss (l : Law k) (m : ∀ t ∈ l, layer a w ≠ t.2.mask) : scan w a l = 0 := by
  induction l with
  | nil => rfl
  | cons h l ih =>
    rw [scan,ih fun t ht => m t (List.mem_cons_of_mem _ ht)]
    simp [value,m h List.mem_cons_self]

theorem pick_eq {t : Index k} (h : checked t = true) :
    pick w a t = scan w a (terms t) := by
  induction t with
  | leaf _ => rfl
  | fork i j l r il ir =>
    simp only [checked,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,bne_iff_ne] at h
    obtain ⟨⟨⟨hl,hr⟩,sl⟩,sr⟩ := h
    rw [pick, terms, append]
    split_ifs with e
    · have z := miss w a (terms r) fun t ht eq => sr t ht (eq ▸ e)
      rw [z,add_zero,il hl]
    have z := miss w a (terms l) fun t ht eq => e (eq.symm ▸ sl t ht)
    rw [z,zero_add,ir hr]

theorem sum_scan (l : Law k) :
    scan w (0,1) l + scan w (1,0) l + scan w (1,1) l = weight w l := by
  induction l with
  | nil => rfl
  | cons h l ih =>
    simp only [scan,weight,pay,mul_add]
    omega

theorem total_eq {t : Index k} (h : checked t = true) : total w t = weight w (terms t) := by
  unfold total
  rw [pick_eq w _ h,pick_eq w _ h,pick_eq w _ h,sum_scan]

end Index
end
end FourColor.Augment.Local.Port.Dual.Moment
