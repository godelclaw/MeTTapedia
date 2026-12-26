import Mettapedia.Combinatorics.WitnessRigidity.BudgetTransport

/-!
# Changing the witness type along an execution history

Each witness has a finite set of successors, possibly empty. Their prices
may include the history. Pull future threshold observations back to the
current menu. The union criterion is necessary and sufficient on that
menu and all its submenus. The transition law composes through finite
branching and does not require distinct histories to stay distinct.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Priced
open Finset
open scoped Classical
variable {W V L X Y Z P Q U : Type*} [Preorder P] [Preorder Q] [Preorder U]

noncomputable def extendMenu (F : W → Finset V) (s : Finset W) := s.biUnion F

theorem mem_extendMenu {F : W → Finset V} {s : Finset W} {v : V} :
    v ∈ extendMenu F s ↔ ∃ w ∈ s, v ∈ F w := mem_biUnion

theorem extend_mono {F : W → Finset V} {s t : Finset W} (h : s ⊆ t) :
    extendMenu F s ⊆ extendMenu F t := by
  intro v hv
  obtain ⟨w, hw, e⟩ := mem_extendMenu.mp hv
  exact mem_extendMenu.mpr ⟨w, h hw, e⟩

theorem extend_assoc (F : W → Finset V) (G : V → Finset L) (s : Finset W) :
    extendMenu (fun w => extendMenu G (F w)) s = extendMenu G (extendMenu F s) := by
  ext u
  simp only [mem_extendMenu]
  grind

/-- A future observation on a single predecessor. -/
def future (F : W → Finset V) (S : V → Y → Prop) (q : V → Y → Q)
    (w : W) (z : Y × Q) := Within S q (F w) z.1 z.2

def Valid (R : W → X → Prop) (p : W → X → P) (F : W → Finset V)
    (S : V → Y → Prop) (q : V → Y → Q) (t : Finset W) :=
  ∀ s ⊆ t, ∀ d ⊆ s, Covers R p s d → Covers S q (extendMenu F s) (extendMenu F d)

variable {R : W → X → Prop} {S : V → Y → Prop} {T : L → Z → Prop}
    {p : W → X → P} {q : V → Y → Q} {u : L → Z → U}
    {F : W → Finset V} {G : V → Finset L} {s d t : Finset W}

theorem pulled_iff :
    Covers (future F S q) (fun _ _ => (0 : ℕ)) s d ↔
      Covers S q (extendMenu F s) (extendMenu F d) := by
  constructor
  · intro h v hv y hy
    obtain ⟨w, hw, e⟩ := mem_extendMenu.mp hv
    obtain ⟨a, ha, ⟨b, hb, ok, le⟩, _⟩ :=
      h w hw (y,q v y) ⟨v, e, hy, le_rfl⟩
    exact ⟨b, mem_extendMenu.mpr ⟨a, ha, hb⟩, ok, le⟩
  · rintro h w hw ⟨y,c⟩ ⟨v, hv, e, le⟩
    obtain ⟨b, hb, ok, cost⟩ := h v (mem_extendMenu.mpr ⟨w, hw, hv⟩) y e
    obtain ⟨a, ha, hba⟩ := mem_extendMenu.mp hb
    exact ⟨a, ha, ⟨b, hba, ok, cost.trans le⟩, le_rfl⟩

theorem valid_iff_safe :
    Valid R p F S q t ↔ Safe R p (future F S q) (fun _ _ => (0 : ℕ)) t :=
  ⟨fun h a ha d hd hc => pulled_iff.mpr (h a ha d hd hc),
    fun h a ha d hd hc => pulled_iff.mp (h a ha d hd hc)⟩

/-- At each successful successor, one old continuation must protect its
price against all permitted replacements of the predecessor. -/
theorem valid_iff :
    Valid R p F S q t ↔
      ∀ w ∈ t, ∀ v ∈ F w, ∀ y, S v y → ∃ x, R w x ∧
        ∀ a ∈ t, R a x → p a x ≤ p w x → Within S q (F a) y (q v y) := by
  rw [valid_iff_safe, safe_iff]
  constructor
  · intro h w hw v hv y hy
    obtain ⟨x, e, lift⟩ := h w hw (y,q v y) ⟨v,hv,hy,le_rfl⟩
    exact ⟨x, e, fun a ha ok le => (lift a ha ok le).1⟩
  · rintro h w hw ⟨y,c⟩ ⟨v, hv, e, le⟩
    obtain ⟨x, hx, lift⟩ := h w hw v hv y e
    refine ⟨x, hx, fun a ha ok cost => ?_⟩
    obtain ⟨b, hb, yes, bound⟩ := lift a ha ok cost
    exact ⟨⟨b, hb, yes, bound.trans le⟩, le_rfl⟩

theorem Valid.trans (h : Valid R p F S q t) (k : Valid S q G T u (extendMenu F t)) :
    Valid R p (fun w => extendMenu G (F w)) T u t := by
  intro s hs d hd hc
  rw [extend_assoc, extend_assoc]
  exact k _ (extend_mono hs) _ (extend_mono hd) (h s hs d hd hc)

/-- After the first transition a further compression can be performed.
Its precondition is needed only on the actual reduced menu. -/
theorem Valid.compress (h : Valid R p F S q t) (hs : s ⊆ t) (hd : d ⊆ s)
    (ok : Covers R p s d) {e : Finset V} (next : Covers S q (extendMenu F d) e) :
    Covers S q (extendMenu F s) e :=
  (h s hs d hd ok).trans next

/-- A common continuation-dependent monotone cost transform is sufficient.
Only the values on accepted witnesses of this menu matter. -/
theorem safe_of_transform {B : W → Y → Prop} {c : W → Y → Q}
    (read : Y → X) (cost : Y → P → Q)
    (mono : ∀ y, Monotone (cost y))
    (ok : ∀ w ∈ t, ∀ y, B w y ↔ R w (read y))
    (bill : ∀ w ∈ t, ∀ y, B w y → c w y = cost y (p w (read y))) :
    Safe R p B c t := by
  rw [safe_iff]
  intro w hw y hy
  refine ⟨read y, (ok w hw y).mp hy, fun v hv e le => ?_⟩
  have yes := (ok v hv y).mpr e
  exact ⟨yes, by rw [bill v hv y yes, bill w hw y hy]; exact mono y le⟩

/-- With one always-accepting continuation, order preservation is necessary
on all prices one is allowed to offer together. -/
theorem single_safe_iff (p : W → P) (q : W → Q) :
    Safe (fun _ (_ : Unit) => True) (fun w _ => p w)
      (fun _ (_ : Unit) => True) (fun w _ => q w) t ↔
      ∀ v ∈ t, ∀ w ∈ t, p v ≤ p w → q v ≤ q w := by
  rw [safe_iff]
  constructor
  · intro h v hv w hw le
    obtain ⟨_, _, e⟩ := h w hw () trivial
    exact (e v hv trivial le).2
  · exact fun h w hw _ _ => ⟨(), trivial, fun v hv _ le => ⟨trivial, h v hv w hw le⟩⟩

end Mettapedia.Combinatorics.WitnessRigidity.Priced
