import MettapediaFourColor.LocalPortBridgeWalk

/-!
# A strip with four vertices per column

A column runs from P through A and B to Q. Between consecutive
columns the edges are P-P, B-A and Q-Q. Group nine consecutive
columns into a block. All adjacency here is on the outside of
a fixed boundary. Its attachments are unrestricted.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Bridge
open SimpleGraph Barrier
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} [Finite V] {K A B C : SimpleGraph V} {W : Finset V}
  {S T : V → Prop} {x y i j k b q : V}

namespace Track
variable {n : ℕ} {u v : Fin n} {a d : Fin 36}

def forward (a d : Fin 36) : Prop :=
  (d.val = a.val + 1 ∧ a.val % 4 ≠ 3) ∨
  (d.val = a.val + 4 ∧ (a.val % 4 = 0 ∨ a.val % 4 = 3)) ∨
  (d.val = a.val + 3 ∧ a.val % 4 = 2)

def seam (a d : Fin 36) : Prop :=
  (a = 32 ∧ d = 0) ∨ (a = 34 ∧ d = 1) ∨ (a = 35 ∧ d = 3)

def edge (u : Fin n) (a : Fin 36) (v : Fin n) (d : Fin 36) : Prop :=
  (u = v ∧ (forward a d ∨ forward d a)) ∨
  (u.val + 1 = v.val ∧ seam a d) ∨ (v.val + 1 = u.val ∧ seam d a)

structure Layout (K : SimpleGraph V) (W : Finset V) (n : ℕ) where
  loc : (Fin n × Fin 36) ↪ V
  all : ∀ i, i ∉ W ↔ ∃ z, loc z = i
  lines : ∀ u a v d, K.Adj (loc (u,a)) (loc (v,d)) ↔ edge u a v d

variable (r : Layout K W n)

def leftOf (i : Fin n) (k : ℕ) (u : Fin n) (a : Fin 36) :=
  36*u.val + a.val < 36*i.val+k

def left (i : Fin n) (k : ℕ) (x : V) :=
  ∃ u a, r.loc (u,a) = x ∧ leftOf i k u a

omit [Finite V] in
theorem at_left (i : Fin n) (k : ℕ) : left r i k (r.loc (u,a)) ↔ leftOf i k u a := by
  constructor
  · rintro ⟨v,d,e,h⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (r.loc.injective e)
    exact h
  exact fun h => ⟨u,a,rfl,h⟩

theorem cross {i : Fin n} {k : ℕ} (width : k = 0 ∨ k = 4 ∨ k = 28 ∨ k = 32)
    (lt : leftOf i k u a) (adj : edge u a v d) (ge : ¬ leftOf i k v d) :
    v = i ∧ (d.val = k ∨ d.val = k+1 ∨ (36*u.val + a.val + 1 = 36*i.val+k ∧ d.val = k+3)) := by
  unfold leftOf at lt ge
  rcases adj with ⟨rfl,h⟩|⟨step,h⟩|⟨step,h⟩
  · unfold forward at h
    omega
  · unfold seam at h
    omega
  omega

def column (i : Fin n) (k : ℕ) (h : k = 0 ∨ k = 4 ∨ k = 28 ∨ k = 32) : Column K W where
  left := left r i k
  prev := r.loc (⟨if k = 0 then i.val-1 else i.val,by split <;> omega⟩,
    ⟨if k = 0 then 35 else k-1,by split <;> omega⟩)
  top := r.loc (i,⟨k+3,by omega⟩)
  upper := r.loc (i,⟨k+2,by omega⟩)
  lower := r.loc (i,⟨k,by omega⟩)
  base := r.loc (i,⟨k+1,by omega⟩)
  off := by
    rintro _ ⟨u,a,rfl,_⟩
    exact (r.all _).mpr ⟨_,rfl⟩
  beyond := by simp only [at_left,leftOf]; omega
  entries := by
    rintro _ y ⟨u,a,rfl,l⟩ e off miss
    obtain ⟨⟨v,d⟩,rfl⟩ := (r.all y).mp off
    rw [at_left] at miss
    obtain ⟨rfl,p⟩ := cross h l ((r.lines _ _ _ _).mp e) miss
    rcases p with z|z|⟨s,t⟩
    · exact .inl (congrArg (fun j => r.loc (_,j)) (Fin.ext z))
    · exact .inr (.inl (congrArg (fun j => r.loc (_,j)) (Fin.ext z)))
    refine .inr (.inr ⟨congrArg r.loc ?_,congrArg (fun j => r.loc (_,j)) (Fin.ext t)⟩)
    apply Prod.ext <;> apply Fin.ext <;> simp only <;> split <;> omega


def early (i : Fin n) : Double K W where
  first := column r i 0 (by decide)
  second := column r i 4 (by decide)
  common := rfl
  distinct := fun eq => (by decide : (35 : Fin 36) ≠ 7) (Prod.mk.inj (r.loc.injective eq)).2

def late (i : Fin n) : Double K W where
  first := column r i 28 (by decide)
  second := column r i 32 (by decide)
  common := rfl
  distinct := fun eq => (by decide : (27 : Fin 36) ≠ 35) (Prod.mk.inj (r.loc.injective eq)).2

def block (j : Fin (2 * n)) : Fin n := ⟨j.val/2, by omega⟩

def span (j : Fin (2 * n)) (a : Fin 36) : Prop :=
  if j.val % 2 = 0 then a.val < 28 else 8 ≤ a.val

def wall (j : Fin (2 * n)) := if j.val % 2 = 0 then early r (block j) else late r (block j)

def chain : Chain K W (2 * n) where
  wall := wall r
  zone := fun i x => ∃ a, r.loc (block i,a) = x ∧ span i a
  prior := by
    rintro i j h x ⟨a,rfl,s⟩
    unfold wall Double.before
    split <;> simp only [early,late,column,at_left,leftOf,block] <;> unfold span at s <;>
      split at s <;> omega
  later := by
    rintro i j h x ⟨a,rfl,s⟩
    have ne (b : Fin 36) (p : 36 * (block i).val + b.val < 36 * (block j).val + a.val) :
        r.loc (block j,a) ≠ r.loc (block i,b) := by
      intro eq
      obtain ⟨u,v⟩ := Prod.mk.inj (r.loc.injective eq)
      rw [u,v] at p
      exact (lt_irrefl _) p
    have miss (k) (p : 36 * (block i).val + k ≤ 36 * (block j).val + a.val) :
        ¬ left r (block i) k (r.loc (block j,a)) := mt (at_left _ _ _).mp (not_lt.mpr p)
    unfold wall Double.after Column.after
    unfold span at s
    split
    · have h' : 36 * (block i).val + 8 ≤ 36 * (block j).val + a.val := by
        simp only [block]
        split at s <;> omega
      exact ⟨⟨miss 0 (by omega),ne 0 (by omega),ne 1 (by omega)⟩,
        miss 4 (by omega),ne 4 (by omega),ne 5 (by omega)⟩
    have h' : 36 * (block i).val + 36 ≤ 36 * (block j).val + a.val := by
      simp only [block]
      omega
    exact ⟨⟨miss 28 (by omega),ne 28 (by omega),ne 29 (by omega)⟩,
      miss 32 (by omega),ne 32 (by omega),ne 33 (by omega)⟩

end Track

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Bridge
