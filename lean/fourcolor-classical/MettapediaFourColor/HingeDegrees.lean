import MettapediaFourColor.HingeCylinder

/-!
# Cancellation along one column of changed diagonals

A change takes the dart at the right endpoint up one row and the dart
at the left endpoint down one row. Counting actual origins makes the
intermediate terms telescope even for patches sharing vertices.
-/
namespace FourColor.HingeCylinder
open CylinderDarts
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {k : ℕ}

def strip (l : ℕ) (s : Site k 1) : Prop := s.1.val < l ∧ s.2 = 0

def degree (l : ℕ) (v : V k 1) : ℕ :=
  (Finset.univ.filter fun d => origin (strip l) d = v).card

def hit (v u : V k 1) : ℤ := if u = v then 1 else 0

theorem count (l : ℕ) (v : V k 1) :
    (degree l v : ℤ) = ∑ d : D k 1, hit v (origin (strip l) d) := by
  simp [degree,hit]

theorem initial (v : V k 1) :
    degree 0 v = EulerianSphere.degree (CylinderHeawood.sphere k 1) v := by
  have eq : origin (k := k) (n := 1) (strip 0) = source k (rot 1) := by
    funext d
    exact (fixed (strip 0) (d := d) (by simp [changed,strip])).1
  rw [degree,eq]
  rfl

theorem added (t : Fin k) (v : V k 1) :
    let s : Site k 1 := (t,0)
    (degree (t.val+1) v : ℤ) - degree t.val v =
      (hit v (tip s false) - hit v (source k (rot 1) (slot s false))) +
      (hit v (tip s true) - hit v (source k (rot 1) (slot s true))) := by
  intro s
  let change (b : Bool) := hit v (tip s b) - hit v (source k (rot 1) (slot s b))
  have before (b : Bool) :
      origin (strip t.val) (slot s b) = source k (rot 1) (slot s b) := by
    apply (fixed _ _).1
    rintro ⟨⟨u,i⟩,hu,e⟩
    have e' : u = s := (unique e).1
    subst u
    exact (lt_irrefl t.val) hu.1
  have after : strip (t.val+1) s := ⟨Nat.lt_succ_self _,rfl⟩
  have off (d : D k 1) (hf : d ≠ slot s false) (ht : d ≠ slot s true) :
      origin (strip (t.val+1)) d = origin (strip t.val) d := by
    by_cases h : ∃ a, changed (strip (t.val+1)) d a
    · obtain ⟨⟨⟨u,i⟩,b⟩,⟨hu,hi⟩,e⟩ := h
      change i = 0 at hi
      subst i
      change u.val < t.val+1 at hu
      change slot (k := k) (n := 1) (u,0) b = d at e
      subst d
      have ne : u ≠ t := by
        intro he
        subst u
        cases b
        · exact hf rfl
        · exact ht rfl
      have neq : u.val ≠ t.val := fun h => ne (Fin.ext h)
      rw [moved _ _ _ ⟨hu,rfl⟩,moved _ _ _ ⟨by change u.val < t.val; omega,rfl⟩]
    · rw [(fixed _ h).1,(fixed _ (d := d) ?_).1]
      rintro ⟨a,⟨lt,e⟩,r⟩
      exact h ⟨a,⟨Nat.lt_succ_of_lt lt,e⟩,r⟩
  rw [count,count,← Finset.sum_sub_distrib]
  have sep : slot s false ≠ slot s true := fun h => Bool.false_ne_true (unique h).2
  calc
    _ = ∑ d : D k 1, ((if d = slot s false then change false else 0) +
        (if d = slot s true then change true else 0)) := by
      apply Finset.sum_congr rfl
      intro d _
      by_cases a : d = slot s false
      · subst d
        rw [moved _ _ _ after,before,ite_eq_left rfl,ite_eq_right sep,add_zero]
      by_cases b : d = slot s true
      · subst d
        rw [moved _ _ _ after,before,ite_eq_right sep.symm,ite_eq_left rfl,zero_add]
      rw [off d a b,ite_eq_right a,ite_eq_right b,sub_self,add_zero]
    _ = _ := by simp [Finset.sum_add_distrib,change]

def atRow (v : V k 1) (j : ℕ) (i : Fin 6) : ℤ :=
  match v with
  | .inl (r,c) => if r.val = j ∧ c = i then 1 else 0
  | .inr _ => 0

theorem telescoping (v : V k 1) (l : ℕ) (bound : l ≤ k) :
    (degree l v : ℤ) = degree 0 v + atRow v 0 1 - atRow v l 1 +
      atRow v (l+1) 0 - atRow v 1 0 := by
  induction l with
  | zero => simp
  | succ l ih =>
    have prev := ih (by omega)
    have step := added (⟨l,bound⟩ : Fin k) v
    have one : rot 1 0 = 1 := by decide +kernel
    have eq (r : Row k) (i : Fin 6) :
        hit v (.inl (r,i)) = atRow v r.val i := by
      rcases v with ⟨q,j⟩ | b
      · simp [hit,atRow,Fin.ext_iff,eq_comm]
      · simp [hit,atRow]
    simp only [slot,tip,source,upper,lower,one,eq,Fin.val_castSucc,Fin.val_succ] at step
    omega

theorem row (r : Row k) (i : Fin 6) (l : ℕ) (bound : l ≤ k) :
    (degree l (k := k) (.inl (r,i)) : ℤ) =
      (if r.val = 0 ∨ r.val = k+1 then 5 else 6) +
      (if r.val = 0 ∧ i = 1 then 1 else 0) -
      (if r.val = l ∧ i = 1 then 1 else 0) +
      (if r.val = l+1 ∧ i = 0 then 1 else 0) -
      (if r.val = 1 ∧ i = 0 then 1 else 0) := by
  rw [telescoping _ l bound,initial,CylinderHeawood.sphere,row_degree]
  simp only [atRow,Fin.ext_iff,Fin.val_zero,Fin.val_last]
  split_ifs <;> norm_num

theorem poles (b : Bool) (l : ℕ) (bound : l ≤ k) :
    degree l (k := k) (.inr b) = 6 := by
  have eq := telescoping (k := k) (.inr b) l bound
  rw [initial,CylinderHeawood.sphere,degree_pole] at eq
  simp [atRow] at eq
  omega

theorem full (v : V k 1) : degree k v = 5 ∨ degree k v = 6 := by
  rcases v with ⟨r,i⟩ | b
  · have eq := row (k := k) r i k le_rfl
    split_ifs at eq <;> omega
  · exact .inr (poles b k le_rfl)

def peak (k : ℕ) : V k 1 := .inl (⟨k,by omega⟩,0)

theorem short (long : 2 ≤ k) (v : V k 1) :
    (degree (k-1) v = 7 ↔ v = peak k) ∧
    (v ≠ peak k → degree (k-1) v = 5 ∨ degree (k-1) v = 6) := by
  rcases v with ⟨r,i⟩ | b
  · have eq := row (k := k) r i (k-1) (by omega)
    simp only [ne_eq,peak,Sum.inl.injEq,Prod.mk.injEq,Fin.ext_iff,Fin.val_zero,Fin.val_one] at *
    split_ifs at eq <;> omega
  · simp [poles b (k-1) (Nat.sub_le k 1),peak]

end
end FourColor.HingeCylinder
