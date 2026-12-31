import MettapediaFourColor.LocalPortPrismLaw

/-!
# Consecutive windows of arbitrary size

The original rim is proper. No nonempty consecutive word can
start cancelling, so some field within two rounds has nonzero
XOR on that window. Choose the window before choosing the field.
-/
namespace FourColor.Augment.Local.Port.Dual.Prism
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {H : SimpleGraph W} {p q r : W → Ink} {n : ℕ} [NeZero n]
  {z : Fin n → W} {i j b c d e f : Fin n} {a : Ink}

theorem Delete.unique {l r : List Ink} (h : Delete l r) (clean : l.IsChain (· ≠ ·)) :
    l = r := by
  induction h with
  | empty => rfl
  | keep _ _ ih => rw [ih clean.tail]
  | @pop x a b h ih =>
    rw [ih clean.tail] at clean
    exact ((List.isChain_cons_cons.mp clean).1 rfl).elim

def portion (w : Word n) (k : ℕ) := (List.range k).map (reel w)
def first (n k : ℕ) (i : Fin n) := decide (i.val < k)

theorem slice_list (w : Word n) {k : ℕ} (kn : k ≤ n) :
    labels (first n k) w = portion w k := by
  have narrow (m : ℕ) (mn : m ≤ n) :
      (List.range m).filter (reel (first n k)) = List.range (min m k) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ,List.filter_append,ih (by omega)]
      have eq : reel (first n k) m = decide (m < k) := by
        unfold reel first
        rw [Fin.natCast_eq_mk mn]
      by_cases small : m < k
      · rw [min_eq_left small.le,min_eq_left small,List.range_succ]
        simp [eq,small]
      rw [min_eq_right (by omega : k ≤ m),min_eq_right (by omega : k ≤ m+1)]
      simp [eq,small]
  rw [labels,flagged,narrow n le_rfl,min_eq_right kn,portion]

theorem clean (disk : PlanarCuts H z) (ok : Vertex.Proper H p) (k : ℕ) :
    (portion (p ∘ z) k).IsChain (· ≠ ·) := by
  open Fin.NatCast in
    apply List.isChain_iff_getElem.mpr
    intro l hl
    simpa [portion,reel] using ok (disk.rim (l : Fin n))

variable [Finite W]

theorem window (disk : PlanarCuts H z) (ok : Vertex.Proper H p) {k : ℕ}
    (pos : 0 < k) (kn : k ≤ n) :
    ∃ q, Rounds H 2 p q ∧ Vertex.Proper H q ∧ (portion (q ∘ z) k).sum ≠ 0 := by
  by_cases start : (portion (p ∘ z) k).sum = 0
  · have bad : stack (labels (first n k) (p ∘ z)) ≠ [] := by
      intro h
      rw [slice_list _ kn] at h
      have empty := ((stack_iff _).mp h).unique (clean disk ok k)
      have := congrArg List.length empty
      simp only [portion,List.length_map,List.length_range,List.length_nil] at this
      omega
    obtain ⟨q,path,good,change⟩ := marks_escape disk ok bad
    rw [slice_list _ kn,slice_list _ kn,start] at change
    exact ⟨q,path,good,change⟩
  exact ⟨p,.stay,ok,start⟩

end
end FourColor.Augment.Local.Port.Dual.Prism
