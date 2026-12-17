import MettapediaFourColor.LocalShadow

/-!
# No nonconstant observation of the input colours survives

Each pair of old colours joins two neighbours of the hole by an odd path.
Any three colours occur on a triangle. Thus every binary grouping has a
monochromatic odd cycle, whatever value is used at the hole. To persist
in a new colouring this cycle needs three new colours for its bit. The
opposite bit needs two more by the splitting lemma.
-/
namespace FourColor.Augment.Local.Shadow

def words : List (List ℕ) :=
  [[1,2,7], [2,3,8], [4,5,11], [1,5,6],
   [0,1,2], [0,2,3], [0,4,5], [0,1,5],
   [0,3,9,15,16,11,5], [0,1,6,13,15,10,3]]

def span (f : ℕ → Bool) (x : ℕ) : List ℕ → Bool
  | [] => false
  | [y] => joined E x y && f x == f y
  | y::z::s =>
    joined E x y && joined E y z && f x == f y && f y == f z && span f z s

def cycle (f : ℕ → Bool) : List ℕ → Bool
  | [] => false
  | x::s => span f x (s ++ [x])

def extend (f : Dye → Bool) (b : Bool) (x : ℕ) := if x = 0 then b else f (old x)

def table (a b c d : Bool) : Dye → Bool
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

set_option maxHeartbeats 900000 in
-- Test the ten odd cycles against the 32 assignments of five bits.
theorem covered : ∀ a b c d e : Bool,
    words.any (cycle (extend (table a b c d) e)) = true := by decide +kernel

theorem cover (f : Dye → Bool) (b : Bool) :
    ∃ w ∈ words, cycle (extend f b) w = true := by
  have eq : table (f 0) (f 1) (f 2) (f 3) = f := by
    funext x
    fin_cases x <;> rfl
  rw [← eq]
  exact List.any_eq_true.mp (covered _ _ _ _ _)

theorem alternate {c : ℕ → Dye} (p : Colours c E) (h : Dye → Bool)
    (wide : ∀ b : Bool, ∃ u v, h u ≠ b ∧ h v ≠ b ∧ u ≠ v)
    (x y z : ℕ) (e : joined E x y = true) (d : joined E y z = true)
    (a : h (c x) = h (c y)) (b : h (c y) = h (c z)) : c x = c z := by
  obtain ⟨u,v,i,j,n⟩ := wide (h (c y))
  have miss (s : Dye) (t : h s ≠ h (c y)) :
      c x ≠ s ∧ c y ≠ s ∧ c z ≠ s :=
    ⟨fun l => t ((congrArg h l.symm).trans a),
     fun l => t (congrArg h l.symm),
     fun l => t ((congrArg h l.symm).trans b.symm)⟩
  have q := miss _ i
  have r := miss _ j
  exact fourth _ _ _ _ _ n q.2.1.symm r.2.1.symm q.1 r.1
    (p.diff e) q.2.2 r.2.2 (p.diff d).symm

theorem odd {c : ℕ → Dye} (p : Colours c E) (h : Dye → Bool)
    (wide : ∀ b : Bool, ∃ u v, h u ≠ b ∧ h v ≠ b ∧ u ≠ v)
    (x y : ℕ) (s : List ℕ) (t : span (h ∘ c) x (s ++ [y]) = true) :
    c x ≠ c y := by
  match s with
  | [] =>
    simp only [List.nil_append,span,Bool.and_eq_true] at t
    exact p.diff t.1
  | [_] => simp [span] at t
  | u::v::s =>
    simp only [List.cons_append,span,Bool.and_eq_true,beq_iff_eq] at t
    obtain ⟨⟨⟨⟨a,b⟩,k⟩,l⟩,w⟩ := t
    rw [alternate p h wide x u v a b k l]
    exact odd p h wide v y s w

/-- Even the two partitions of colours are allowed to be different. -/
theorem no_bit {c : ℕ → Dye} (p : Colours c E) (f h : Dye → Bool)
    (same : ∀ x, outside x → f (old x) = h (c x)) : ∀ i j, f i = f j := by
  by_contra! r
  obtain ⟨i,j,d⟩ := r
  have wide (b : Bool) : ∃ u v, h u ≠ b ∧ h v ≠ b ∧ u ≠ v := by
    obtain ⟨k,n⟩ : ∃ k, f k ≠ b :=
      if e : f i = b then ⟨j,fun t => d (e.trans t.symm)⟩ else ⟨i,e⟩
    obtain ⟨x,y,a,l,s,t,q⟩ := split_class p k
    exact ⟨_,_,by rw [← same _ a,s]; exact n,by rw [← same _ l,t]; exact n,q⟩
  let c' := fun x => c (if x ≤ 16 then x else 3)
  have p' : Colours c' E := by
    intro e t
    have a := (show ∀ e ∈ E, e.1 ≤ 16 ∧ e.2 ≤ 16 by decide +kernel) e t
    simp only [c',ite_eq_left a.1,ite_eq_left a.2]
    exact p e t
  have eq : extend f (h (c 0)) = h ∘ c' := by
    funext x
    by_cases zero : x = 0
    · subst x; rfl
    by_cases small : x ≤ 16
    · simp [extend,zero,c',small,same x ⟨by omega,small⟩]
    have big : x ≥ 17 := by omega
    have o : old x = old 3 := by
      obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le big
      rw [Nat.add_comm]
      rfl
    simp [extend,zero,c',small,o,same 3 (by decide)]
  obtain ⟨w,_,t⟩ := cover f (h (c 0))
  rw [eq] at t
  cases w with
  | nil => contradiction
  | cons x s => exact odd p' h wide x x s t rfl

theorem no_observation {A : Type*} {c : ℕ → Dye} (p : Colours c E)
    (f h : Dye → A) (same : ∀ x, outside x → f (old x) = h (c x)) :
    ∀ i j, f i = f j := by
  classical
  intro i j
  let test := fun x => decide (f i = x)
  have e := no_bit p (test ∘ f) (test ∘ h)
    (fun x a => congrArg test (same x a)) i j
  simpa [test] using e

theorem solved : Colours (fun x => List.getD
    ([2,0,1,3,0,1,3,2,0,2,1,3,0,1,3,0,2] : List Dye) x 0) E := by
  decide +kernel

end FourColor.Augment.Local.Shadow
