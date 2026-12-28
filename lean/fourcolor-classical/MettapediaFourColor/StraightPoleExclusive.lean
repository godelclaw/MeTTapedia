import MettapediaFourColor.StraightPoleSelection

/-!
# What a separated set can exchange at one vertex
-/
namespace FourColor.Augment.Local.Straight.Surround.Selection
open SimpleGraph
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {W : Type} {G : SimpleGraph W} {s I : Finset W} {w : W → ℕ} {a b c x y z : W}

/-- The neighbours of x whose only neighbour in I is x. -/
def exclusive (G : SimpleGraph W) (s I : Finset W) (x : W) :=
  (links G s x).filter fun y => ∀ z ∈ I, G.Adj y z → z = x

theorem mem_exclusive :
    y ∈ exclusive G s I x ↔ y ∈ s ∧ G.Adj x y ∧ ∀ z ∈ I, G.Adj y z → z = x := by
  simp only [exclusive,links,Finset.mem_filter,and_assoc]

theorem exclusive_subset (G : SimpleGraph W) (s I : Finset W) (x : W) :
    exclusive G s I x ⊆ links G s x := Finset.filter_subset _ _

variable (opt : Best G s w I) (hx : x ∈ I)
include opt hx

omit hx in
theorem Best.replace_one (hy : y ∈ exclusive G s I x) :
    Separate G (insert y (I.erase x)) := by
  exact add_free (fun _ ha _ hb => opt.free _ (Finset.mem_of_mem_erase ha) _
    (Finset.mem_of_mem_erase hb)) fun z m e =>
      (Finset.mem_erase.mp m).1 ((mem_exclusive.mp hy).2.2 z (Finset.mem_of_mem_erase m) e)

theorem Best.below (hy : y ∈ exclusive G s I x) : w y ≤ w x := by
  have off : y ∉ I.erase x :=
    fun m => opt.free _ hx _ (Finset.mem_of_mem_erase m) (mem_exclusive.mp hy).2.1
  have step := opt.weight _ (Finset.insert_subset (mem_exclusive.mp hy).1
    (Finset.erase_subset _ _ |>.trans opt.subset)) (opt.replace_one hy)
    (by rw [Finset.card_insert_of_notMem off,Finset.card_erase_add_one hx])
  rw [Finset.sum_insert off,← Finset.add_sum_erase I w hx] at step
  exact Nat.le_of_add_le_add_right step

theorem Best.pair (hy : y ∈ exclusive G s I x) (hz : z ∈ exclusive G s I x)
    (ne : y ≠ z) : G.Adj y z := by
  by_contra miss
  have free := add_free (a := y) (opt.replace_one hz) (by
    intro b hb e
    rcases Finset.mem_insert.mp hb with rfl|u
    · exact miss e
    exact (Finset.mem_erase.mp u).1 ((mem_exclusive.mp hy).2.2 b (Finset.mem_of_mem_erase u) e))
  have more := opt.size _ (Finset.insert_subset (mem_exclusive.mp hy).1
    (Finset.insert_subset (mem_exclusive.mp hz).1
      ((Finset.erase_subset _ _).trans opt.subset))) free
  have out {v} (h : v ∈ exclusive G s I x) : v ∉ I.erase x :=
    fun m => opt.free _ hx _ (Finset.mem_of_mem_erase m) (mem_exclusive.mp h).2.1
  rw [Finset.card_insert_of_notMem (by simp [ne,out hy]),Finset.card_insert_of_notMem (out hz),
    Finset.card_erase_add_one hx] at more
  omega

omit opt hx in
def ThinLinks (G : SimpleGraph W) (s : Finset W) :=
  ∀ x ∈ s, ∀ a ∈ links G s x, ∀ b ∈ links G s x, ∀ c ∈ links G s x,
    G.Adj a b → G.Adj a c → ¬G.Adj b c

theorem Best.two (thin : ThinLinks G s) : (exclusive G s I x).card ≤ 2 := by
  by_contra! h
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := Finset.two_lt_card_iff.mp h
  have e := exclusive_subset G s I x
  exact thin x (opt.subset hx) _ (e ha) _ (e hb) _ (e hc)
    (opt.pair hx ha hb ab) (opt.pair hx ha hc ac) (opt.pair hx hb hc bc)

end
end FourColor.Augment.Local.Straight.Surround.Selection
