import MettapediaFourColor.LocalPortWidenRotate

/-!
# An exact certificate of conflict between successive lists
-/
namespace FourColor.Augment.Local.Port.Vertex.Widen.Track
open SimpleGraph Mettapedia.GraphTheory.FourColor
open Port.Dual Dual.Moment RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {C I : Type} {S : I → I} {A : I → C → Prop}
    {i : I} {c : C} {n N : ℕ}

def Only (B : C → Prop) (x : C) := B x ∧ ∀ y, B y → y = x

/-- A proof that a colour is unavoidable, given only the lists on
a directed segment. The index counts edges from the first forced site. -/
inductive Pin (S : I → I) (A : I → C → Prop) : ℕ → I → C → Prop
  | start {i x} (single : Only (A i) x) : Pin S A 0 i x
  | step {n i x y} (before : Pin S A n i x)
      (single : Only (fun z => A (S i) z ∧ x ≠ z) y) : Pin S A (n+1) (S i) y

def Clash (N : ℕ) (S : I → I) (A : I → C → Prop) :=
  ∃ n, n < N ∧ ∃ i x, Pin S A n i x ∧ Only (A (S i)) x

def Solves (S : I → I) (A : I → C → Prop) (r : I → C) :=
  ∀ i, A i (r i) ∧ r i ≠ r (S i)

theorem Pin.read (t : Pin S A n i c) {r : I → C} (s : Solves S A r) : r i = c := by
  induction t with
  | start a => exact a.2 _ (s _).1
  | step _ a ih => exact a.2 _ ⟨(s _).1,ih ▸ (s _).2⟩

theorem clear {r : I → C} (s : Solves S A r) : ¬Clash N S A := by
  rintro ⟨n,_,i,x,a,b⟩
  exact (s i).2 ((a.read s).trans (b.2 _ (s _).1).symm)

/-- Right endpoints of all partial colourings starting at i. -/
def Live (S : I → I) (A : I → C → Prop) (i : I) : ℕ → C → Prop
  | 0, x => A i x
  | n+1, x => A (S (S^[n] i)) x ∧ ∃ y, Live S A i n y ∧ y ≠ x

theorem viable (somewhere : ∀ i, ∃ x, A i x) (no : ¬Clash N S A)
    (i : I) (le : n ≤ N) :
    (∃ x, Live S A i n x) ∧
    ∀ x, Only (Live S A i n) x → ∃ k, k ≤ n ∧ Pin S A k (S^[n] i) x := by
  induction n with
  | zero =>
    simp only [Live,Function.iterate_zero_apply]
    exact ⟨somewhere i,fun x a => ⟨0,le_rfl,.start a⟩⟩
  | succ n ih =>
    obtain ⟨⟨x,hx⟩,pin⟩ := ih (by omega)
    rw [Function.iterate_succ_apply']
    let j := S^[n] i
    constructor
    · by_contra two
      obtain ⟨y,hy⟩ := somewhere (S j)
      have same {z w} (a : Live S A i n z) (b : A (S j) w) : z = w := by
        by_contra g
        exact two ⟨w,by rw [Live]; exact ⟨b,z,a,g⟩⟩
      obtain ⟨k,b,t⟩ := pin y ⟨same hx hy ▸ hx,fun _ e => same e hy⟩
      exact no ⟨k,by omega,j,y,t,hy,fun z e => (same hx e).symm.trans (same hx hy)⟩
    · rintro y ⟨hy,unique⟩
      rw [Live] at hy
      by_cases other : ∃ t, A (S j) t ∧ y ≠ t
      · obtain ⟨t,a,d⟩ := other
        have eq {z} (e : Live S A i n z) : z = t := by
          by_contra g
          exact d (unique t (by rw [Live]; exact ⟨a,z,e,g⟩)).symm
        obtain ⟨k,b,q⟩ := pin t ⟨eq hx ▸ hx,fun z => eq⟩
        refine ⟨k+1,by omega,.step q ⟨⟨hy.1,d.symm⟩,?_⟩⟩
        rintro z ⟨e,g⟩
        exact unique z (by rw [Live]; exact ⟨e,t,eq hx ▸ hx,g⟩)
      · refine ⟨0,Nat.zero_le _,.start ⟨hy.1,fun t a => ?_⟩⟩
        exact (of_not_not fun d => other ⟨t,a,d⟩).symm

end
end FourColor.Augment.Local.Port.Vertex.Widen.Track
