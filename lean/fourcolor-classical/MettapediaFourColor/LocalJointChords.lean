import MettapediaFourColor.LocalParityRoute

/-!
# Shared edges of two perfect matchings

Keep B and repair H. Remove their common edges, then permit edits
in A, a subgraph of the complementary cycles of B. Exact solvability
depends only on the parity of the marked ends in each component of A.
In particular, if every common edge is a chord of a complementary
cycle, all can be repaired simultaneously.
-/

namespace FourColor.Augment.Local.Route
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} {G B H A : SimpleGraph V}

theorem stays.walk {S : V → Prop} (c : stays A S) {i j} (u : S i) (e : A.Reachable i j) :
    S j := by
  rw [reachable_iff_reflTransGen] at e
  induction e with
  | refl => exact u
  | tail _ a ih => exact c ih a

def marked (B H : SimpleGraph V) (i : V) : Prop := ∃ j, B.Adj i j ∧ H.Adj i j

theorem ends (h : Full G H) (B : SimpleGraph V) (i : V) :
    need (H \ B) i = if marked B H i then 1 else 0 := by
  obtain ⟨j,e⟩ := h.hit i
  have b : marked B H i ↔ B.Adj i j :=
    ⟨fun ⟨k,d,a⟩ => h.unique a e ▸ d,fun t => ⟨j,t,e⟩⟩
  have q : (∃ k, (H \ B).Adj i k) ↔ ¬B.Adj i j :=
    ⟨fun ⟨k,d,a⟩ => h.unique d e ▸ a,fun t => ⟨j,e,t⟩⟩
  simp only [need,b,q]; split <;> simp_all

def chords (A B H : SimpleGraph V) : Prop :=
  ∀ ⦃i j⦄, B.Adj i j → H.Adj i j → A.Reachable i j

variable [Fintype V]

def joint (A B H : SimpleGraph V) : Prop :=
  ∀ S, stays A S → weight (fun i => S i ∧ marked B H i) = 0

/-- More generally we can pair the marked ends across different edges. -/
theorem joint_of_pairs {P : SimpleGraph V} (p : PairingChange P P)
    (pair : ∀ i, marked B H i → ∃ j, P.Adj i j ∧ marked B H j ∧ A.Reachable i j) :
    joint A B H := by
  intro S c
  apply weight_pair p
  rintro i ⟨b,t⟩
  obtain ⟨j,u,a,d⟩ := pair i t
  exact ⟨j,u,c.walk b d,a⟩

theorem chords.joint (h : Full G H) (c : chords A B H) : joint A B H := by
  refine joint_of_pairs (P := H) ⟨le_rfl,h.unique⟩ ?_
  rintro i ⟨j,d,e⟩
  exact ⟨j,e,⟨i,d.symm,e.symm⟩,c d e⟩

theorem parity_iff (h : Full G H) :
    evenOn A (need (H \ B)) ↔ joint A B H := by
  have test (S : V → Prop) :
      ∑ i, (if S i then need (H \ B) i else 0) =
      weight (fun i => S i ∧ marked B H i) := by
    simp only [weight,Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases b : S i <;> simp [b,ends h]
  simp only [evenOn,joint,test]

variable [DecidableRel G.Adj]

theorem joint_iff (g : Geometry G) (b : Full G B) (h : Full G H) (a : A ≤ G \ B) :
    joint A B H ↔ ∃ K, Full (G \ B) K ∧ fixes A (H \ B) K := by
  have p : PairingChange (G \ B) (H \ B) :=
    ⟨fun _ _ e => ⟨h.sub e.1,e.2⟩,fun _ _ _ e d => h.unique e.1 d.1⟩
  exact (parity_iff h).symm.trans (repair_iff
    (fun i => (SimpleGraph.degree_instance_independent i _ _).trans (b.two g i)) p a).symm

theorem joint.colour (g : Geometry G) (b : Full G B) (h : Full G H) (a : A ≤ G \ B)
    (j : joint A B H) : TaitColorable G := by
  obtain ⟨K,p,_⟩ := (joint_iff g b h a).mp j
  have k : Full G K := ⟨⟨fun _ _ e => (p.sub e).1,p.unique⟩,p.hit⟩
  exact duet_finish g b k (fun _ _ e d => (p.sub d).2 e)

theorem chords.colour (g : Geometry G) (b : Full G B) (h : Full G H)
    (c : chords (G \ B) B H) : TaitColorable G :=
  (c.joint h).colour g b h le_rfl

end
end FourColor.Augment.Local.Route
